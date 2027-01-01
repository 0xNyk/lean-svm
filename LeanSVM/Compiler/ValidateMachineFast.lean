import LeanSVM.Compiler.MachineReplayWalk
import LeanSVM.Compiler.ValidateMachineCalls

/-! Record the terminator positions while emitting the function. The replay walk's
    `termPc_at` justifies both the positions and the marked-prefix comparison. -/

namespace LeanSVM.Compiler.ValidateMachineFast

open LeanSVM.SBPF LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open ProgramRefinement ProgramBlockRefinement ProgramEdgeRefinement ProgramEndToEnd
open MachineReplayFast MachineReplayWalk CertifiedEmission

private theorem locs (fc : FuncCert) (v : VReg) :
    fc.alloc.locs.get? v = fc.alloc.locs.toList.lookup v := by
  suffices ∀ l : List (VReg × Loc), (∀ x, (v, x) ∈ l ↔ fc.alloc.locs[v]? = some x) →
      fc.alloc.locs[v]? = l.lookup v from
    this _ (fun _ => Std.HashMap.mem_toList_iff_getElem?_eq_some)
  intro l
  induction l with
  | nil =>
    intro h
    cases he : fc.alloc.locs[v]? with
    | none => rfl
    | some x => exact (List.not_mem_nil ((h x).mpr he)).elim
  | cons a t ih =>
    intro h
    by_cases hv : v = a.1
    · simp only [List.lookup, beq_iff_eq.mpr hv]
      exact (h a.2).mp (List.mem_cons.mpr (.inl (by rw [hv])))
    · simp only [List.lookup, beq_eq_false_iff_ne.mpr hv]
      apply ih
      intro x
      rw [← h, List.mem_cons, or_iff_right (fun e => hv (congrArg Prod.fst e))]

/-- Record the terminator PC and the comparison counter on entry to the block. -/
private def emit (head : Block → St → St) (term : Term → Option BlockId → St → St) :
    List Block → St → Array Insn × List (Block × Nat × Nat)
  | [], s => (s.1, [])
  | b :: rest, s =>
    let h := head b s
    let pc := h.1.size
    let r := emit head term rest (term b.term (rest.head?.map (·.id)) h)
    (r.1, (b, pc, s.2) :: r.2)

/-- Keep the emitter tail-recursive even for functions with many blocks. -/
private def emitRev (head : Block → St → St) (term : Term → Option BlockId → St → St) :
    List Block → St → List (Block × Nat × Nat) → Array Insn × List (Block × Nat × Nat)
  | [], s, acc => (s.1, acc.reverse)
  | b :: rest, s, acc =>
    let h := head b s
    let acc := (b, h.1.size, s.2) :: acc
    emitRev head term rest (term b.term (rest.head?.map (·.id)) h) acc

private theorem emitRev_eq (head : Block → St → St) (term : Term → Option BlockId → St → St)
    (bs : List Block) (s : St) (acc : List (Block × Nat × Nat)) :
    emitRev head term bs s acc =
      ((emit head term bs s).1, acc.reverse ++ (emit head term bs s).2) := by
  induction bs generalizing s acc with
  | nil => simp [emitRev, emit]
  | cons b rest ih => simp only [emitRev, emit, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private def record (fc : FuncCert) :=
  let a := fc.alloc
  let bs := a.orderedBlocks.toList
  let m := bs.foldl (fun (t : Std.HashMap BlockId Block) b => t.insert b.id b) {}
  emitRev (emitHeadWith fc.func (getLoc a) (loadVReg a) (storeVReg a) (callArgMoves a))
    (emitTermWith fc.func (getLoc a) (loadVReg a) (fun k => m.get? k)) bs (#[], 0) []

private theorem record_eq (fc : FuncCert) :
    record fc = emit (headL fc.func fc.alloc.locs.toList)
      (termL fc.func fc.alloc.locs.toList (findIn fc.alloc.orderedBlocks.toList))
      fc.alloc.orderedBlocks.toList (#[], 0) := by
  let a := fc.alloc
  let ls := a.locs.toList
  have hg : getLoc a = getLocL ls := funext (getLoc_eq_L a ls (locs fc))
  have hl : loadVReg a = loadVRegL ls :=
    funext fun v => funext fun r => funext (loadVReg_eq_L a ls (locs fc) v r)
  have hs : storeVReg a = storeVRegL ls :=
    funext fun v => funext fun r => funext (storeVReg_eq_L a ls (locs fc) v r)
  have hc : callArgMoves a = callArgMovesL ls := funext (callArgMoves_eq_L a ls (locs fc))
  have hf : (fun k => (a.orderedBlocks.toList.foldl
      (fun (t : Std.HashMap BlockId Block) b => t.insert b.id b) {}).get? k) =
      findIn a.orderedBlocks.toList := funext (foldl_insert_blkMap_get? _)
  unfold record
  dsimp only
  rw [hg, hl, hs, hc, hf, emitRev_eq]
  rfl

private theorem code_eq (fc : FuncCert) :
    (record fc).1 = generateFuncCodeWithAlloc fc.func fc.alloc := by
  rw [record_eq, generateFuncCodeWithAlloc_eq_L _ _ _ (locs fc), generate_eq]
  generalize findIn fc.alloc.orderedBlocks.toList = find
  generalize fc.alloc.orderedBlocks.toList = bs
  generalize ((#[] : Array Insn), (0 : Nat)) = s
  induction bs generalizing s with
  | nil => rfl
  | cons b rest ih => rw [emit, blocksL_cons]; exact ih _

/-- Use first-occurrence indexes for both lookups, including on malformed inputs. -/
private structure Index where
  label : String → Option Nat
  block : BlockId → Option Block

private def indexed (fc : FuncCert) (code : Array Insn) : Index :=
  let labels := buildLabelMap code
  let blocks := indexFirst (·.id) fc.func.blocks.toList
  ⟨(labels[·]?), (blocks[·]?)⟩

private theorem indexed_eq (fc : FuncCert) (code : Array Insn) :
    indexed fc code = ⟨findLabelIdx code, findBlock? fc.func.blocks.toList⟩ := by
  dsimp only [indexed]
  congr 1
  · funext k; exact buildLabelMap_get?_eq_findLabelIdx code k
  · funext k; exact indexFirst_getElem? _ _ _

private def target (fc : FuncCert) (ix : Index) (b : Block)
    (edge : BlockId × Array VReg) : Bool :=
  match ix.block edge.1 with
  | none => false
  | some tb => decide (TargetChecks fc b tb edge.2) &&
    (ix.label (blockLabel fc.func edge.1)).isSome

private def dataCheck (fc : FuncCert) (ix : Index) (b : Block) : Bool :=
  let live := liveAtTerm fc b
  live.all (vregLocValid (alignedBaseStack fc.func.stackAllocBytes) fc.alloc.totalStackBytes fc.alloc) &&
  b.term.usedRegs.toList.all (fun v => live.contains v) &&
  b.term.edges.all (target fc ix b) &&
  (operandCode fc.alloc b.term).all moveInsn &&
  (match b.term with
   | .brCmp _ _ r _ _ _ _ =>
     if isNonRegLoc fc.alloc r then live.all (fun v => getLoc fc.alloc v != .reg .r5) else true
   | _ => true)

private def arm (fc : FuncCert) (code : Array Insn) (ix : Index) (b : Block) (dpc : Nat)
    (a : Bool × BlockId × Array VReg) : Bool :=
  match ix.block a.2.1, ix.label (blockLabel fc.func a.2.1) with
  | some tb, some dst =>
    let moves := edgeCode fc tb.params a.2.2
    match termTest fc.alloc b.term with
    | none => checkPathWith (code[·]?) ix.label (code.size + 1) dpc moves dst
    | some test => checkChoiceWith (code[·]?) ix.label (code.size + 1) dpc test a.1 moves dst
  | _, _ => false

/-- Try the recorded comparison counter before allocating the full search range.
    This optimization and the local label index follow useGIWAdex's PR #308. -/
private def tryCounter (guess limit : Nat) (test : Nat → Bool) : Bool :=
  (decide (guess < limit) && test guess) || (List.range limit).any test

private theorem tryCounter_eq (guess limit : Nat) (test : Nat → Bool) :
    tryCounter guess limit test = (List.range limit).any test := by
  apply Bool.eq_iff_iff.mpr
  simp only [tryCounter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact or_iff_right_of_imp fun h => ⟨guess, List.mem_range.mpr h.1, h.2⟩

private def blockCheck (p : Program) (W : Array Insn) (m : Std.HashMap String Nat)
    (fc : FuncCert) (o : Nat) (code : Array Insn) (ix : Index) (b : Block) (pc counter : Nat) : Bool :=
  let ops := operandCode fc.alloc b.term
  let dpc := pc + ops.length
  localBlock p fc b && dataCheck fc ix b &&
  (ix.block b.id == some b) &&
  checkPathWith (code[·]?) ix.label (code.size + 1) pc ops dpc &&
  (termArms b.term).all (arm fc code ix b dpc) &&
  (match b.term with
   | .ret _ | .retTagWord _ _ => decide (code[dpc]? = some .exit)
   | .unreach => false
   | _ => true) &&
  tryCounter counter (code.size + 1) fun c =>
    let L := blockCode fc b c
    let a := bodyPcWithMap W m fc o b
    decide (a + L.length = o + pc) &&
      checkPlaced W L.toArray a && checkLabelsWithMap m L.toArray a

private def spec (p : Program) (W : Array Insn) (fc : FuncCert) (o : Nat) (b : Block) :=
  (localBlock p fc b && checkEdgeRefinement fc b) && checkLayout W fc o b

private theorem block_eq (p : Program) (W : Array Insn) (fc : FuncCert) (o : Nat) (b : Block)
    (he : blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList = true)
    (hn : listNoDup (fc.alloc.orderedBlocks.toList.map (·.id)) = true)
    (hp : (generateFuncCodeWithAlloc fc.func fc.alloc).toList.take (termPc fc b) =
      (markedCode fc b).toList.take (termPc fc b)) :
    ∀ c, blockCheck p W (buildLabelMap W) fc o (generateFuncCodeWithAlloc fc.func fc.alloc)
      (indexed fc (generateFuncCodeWithAlloc fc.func fc.alloc)) b (termPc fc b) c = spec p W fc o b := by
  intro c
  have hd : dataCheck fc ⟨findLabelIdx (generateFuncCodeWithAlloc fc.func fc.alloc),
      findBlock? fc.func.blocks.toList⟩ b =
      checkDataRefinement fc b := rfl
  apply Bool.eq_iff_iff.mpr
  unfold spec checkEdgeRefinement
  simp only [blockCheck, indexed_eq, tryCounter_eq, hd, Bool.and_eq_true, decide_eq_true_eq, EmittedChecks, he, hn,
    hp, dispatchPc, checkLayout, bodyPcWithMap_eq_bodyPc, checkLabelsWithMap_eq_checkLabels,
    true_and, and_true, and_assoc]
  rfl

private theorem walk_eq (p : Program) (W : Array Insn) (fc : FuncCert) (o : Nat)
    (he : blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList = true)
    (hn : listNoDup (fc.alloc.orderedBlocks.toList.map (·.id)) = true)
    (hu : Unique (generateFuncCodeWithAlloc fc.func fc.alloc)) :
    (record fc).2.all (fun r => blockCheck p W (buildLabelMap W) fc o
      (generateFuncCodeWithAlloc fc.func fc.alloc)
      (indexed fc (generateFuncCodeWithAlloc fc.func fc.alloc)) r.1 r.2.1 r.2.2) =
      fc.alloc.orderedBlocks.toList.all (spec p W fc o) := by
  let ls := fc.alloc.locs.toList
  let ob := fc.alloc.orderedBlocks
  have hg := generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls (locs fc)
  rw [hg] at hu
  rw [record_eq]
  suffices ∀ (rest pre : List Block) (st : St), ob.toList = pre ++ rest →
      st = walkTo fc.func ls (findIn ob.toList) (rest.head?.map (·.id)) pre (#[], 0) →
      (emit (headL fc.func ls) (termL fc.func ls (findIn ob.toList)) rest st).2.all
        (fun r => blockCheck p W (buildLabelMap W) fc o
          (generateFuncCodeWithAlloc fc.func fc.alloc)
      (indexed fc (generateFuncCodeWithAlloc fc.func fc.alloc)) r.1 r.2.1 r.2.2) =
      rest.all (spec p W fc o) from this ob.toList [] _ rfl rfl
  intro rest
  induction rest with
  | nil => intros; rfl
  | cons b t ih =>
    intro pre st hsplit hst
    have hs : st = walkTo fc.func ls (findIn ob.toList) (some b.id) pre (#[], 0) := hst
    have ha := ids_apart ob.toList pre t b hsplit hn
    have ht := termPc_at fc.func ob ls pre t b hsplit ha.1 ha.2 hu
    rw [← hs] at ht
    obtain ⟨hpc, hp⟩ := ht
    have hpos : termPc fc b = (headL fc.func ls b st).1.size :=
      (termPc_eq_L fc ls (locs fc) b).trans hpc
    have hprefix : (generateFuncCodeWithAlloc fc.func fc.alloc).toList.take (termPc fc b) =
        (markedCode fc b).toList.take (termPc fc b) := by
      rw [hg, markedCode_eq_L fc ls (locs fc), hpos]
      exact hp
    simp only [emit, List.all_cons]
    congr 1
    · rw [← hpos, block_eq p W fc o b he hn hprefix]
    · apply ih (pre ++ [b])
      · rw [hsplit]; simp
      · rw [walkTo_snoc, hs]

/-- Keep the specification as fallback outside the replay walk's hypotheses. -/
private def checks (p : Program) (W : Array Insn) (m : Std.HashMap String Nat)
    (fc : FuncCert) (o : Nat) (r : Array Insn × List (Block × Nat × Nat)) : Bool :=
  checkLabelsWithMap m r.1 o &&
  if blocksLookupEquivFast fc.func.blocks.toList fc.alloc.orderedBlocks.toList &&
     listNoDupFast (fc.alloc.orderedBlocks.toList.map (·.id)) then
    let ix := indexed fc r.1
    checkParameters fc && r.2.all (fun x => blockCheck p W m fc o r.1 ix x.1 x.2.1 x.2.2)
  else checkFunction p fc && checkFunctionLayoutWithMap W m fc o

private theorem checks_eq (p : Program) (W : Array Insn) (fc : FuncCert) (o : Nat) :
    checks p W (buildLabelMap W) fc o (record fc) =
      (checkLabels W (generateFuncCodeWithAlloc fc.func fc.alloc) o &&
        (checkFunction p fc && checkFunctionLayout W fc o)) := by
  simp only [checks, code_eq, checkLabelsWithMap_eq_checkLabels, blocksLookupEquivFast_eq,
    listNoDupFast_eq, checkFunctionLayoutWithMap_eq_checkFunctionLayout]
  cases hl : checkLabels W (generateFuncCodeWithAlloc fc.func fc.alloc) o
  · simp
  split
  · rename_i h
    obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.mp h
    rw [walk_eq p W fc o he hn (unique_of_checkLabels _ _ _ hl)]
    have sub : ∀ b ∈ fc.func.blocks.toList, b ∈ fc.alloc.orderedBlocks.toList := by
      intro b hb
      obtain ⟨x, hx, hbx⟩ := List.any_eq_true.mp
        (List.all_eq_true.mp (all_mem_of_blocksLookupEquiv _ _ he) b hb)
      exact (of_decide_eq_true hbx).symm ▸ hx
    have dropCopy (f : Block → Bool) :
        (fc.func.blocks.toList ++ fc.alloc.orderedBlocks.toList).all f =
          fc.alloc.orderedBlocks.toList.all f := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_append]
      exact ⟨fun h b hb => h b (.inr hb), fun h b hb => h b (hb.elim (sub b) id)⟩
    apply Bool.eq_iff_iff.mpr
    simp only [checkFunction, checkFunctionLayout, dropCopy, spec, List.all_eq_true,
      Bool.and_eq_true, forall_and, and_assoc, localBlock_all]
  · rfl

private def prologue (fc : FuncCert) (code : Array Insn) (name : String) : Bool :=
  decide (code[0]? = some (.label name)) &&
  decide (findLabelIdx code name = some 0) &&
  checkPath code (code.size + 1) 0 (prologueCode fc) (1 + (prologueCode fc).length)

/-- Retain the source emissions used to assemble the whole program so the
    equality checks need only generate the certificate side (also used in #308). -/
private def source (x : FuncCert × Func) := (x, generateFuncCodeWithAlloc x.2 x.1.alloc)

private def helpers (p : Program) (W : Array Insn) (m : Std.HashMap String Nat) :
    List ((FuncCert × Func) × Array Insn) → Nat → Bool
  | [], _ => true
  | ((fc, f), code) :: rest, o =>
    let r := record fc
    decide (code = r.1) &&
    (!fc.func.isEntry && checkParameters fc && prologue fc r.1 fc.func.labelPrefix) &&
    checkPlaced W r.1 o && checks p W m fc o r &&
    decide (m[f.labelPrefix]? = some o) && helpers p W m rest (o + r.1.size)

private theorem helpers_eq (p : Program) (W : Array Insn) (pairs : List (FuncCert × Func)) (o : Nat) :
    helpers p W (buildLabelMap W) (pairs.map source) o = checkProgramHelpers p W pairs o := by
  induction pairs generalizing o with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨fc, f⟩
    simp only [List.map_cons, source, helpers, checkProgramHelpers, checkEmission, checkHelperPrologue, prologue, checks_eq, code_eq,
      buildLabelMap_get?_eq_findLabelIdx, ih]
    ac_rfl

def validate (p : Program) (ec : FuncCert) (hs : List FuncCert) : Bool :=
  let entry := generateFuncCodeWithAlloc p.entry ec.alloc
  let pairs := (List.zip hs p.helpers.toList).map source
  let W := pairs.foldl (fun w x => w ++ x.2) entry
  let m := buildLabelMap W
  let r := record ec
  validateProgramRefinement p ec hs && decide (entry = r.1) &&
  ec.func.isEntry && prologue ec r.1 "entrypoint" && checkPlaced W r.1 0 && checks p W m ec 0 r &&
  helpers p W m pairs r.1.size

@[csimp] theorem validate_eq : validateMachineProgram = validate := by
  funext p ec hs
  have hw : ((List.zip hs p.helpers.toList).map source).foldl (fun w x => w ++ x.2)
      (generateFuncCodeWithAlloc p.entry ec.alloc) = certifiedInsns p ec hs := by
    rw [List.foldl_map]
    rfl
  rw [validateMachineProgram_eq]
  simp only [validate, hw, checks_eq, code_eq, helpers_eq, checkEmission, checkEntryPrologue, prologue]
  ac_rfl

end LeanSVM.Compiler.ValidateMachineFast
