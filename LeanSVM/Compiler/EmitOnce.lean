/-
  LeanSVM.Compiler.EmitOnce (`lean-svm#307`): where the terminators of a function start, from one
  generation of its code.

  `termPc` generates the whole function once more for each block, with the terminator of that block
  replaced. `emitOnce` generates it once and notes where each terminator starts. `termPc_eq_place`
  shows that both agree, for every certificate: also for one with a block or a label twice.
-/
import LeanSVM.Compiler.EmitAppend
import LeanSVM.Compiler.ProgramEdgeRefinement

set_option autoImplicit false

namespace LeanSVM.Compiler.EmitOnce

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.EmitAppend LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramEdgeRefinement

/-- Where the terminator of a block starts, and the block that comes next. -/
abbrev Place := Nat × Option BlockId

section
variable (f : Func) (getL : VReg → Loc) (loadV : VReg → Reg → Array Insn → Reg × Array Insn)
  (storeV : VReg → Reg → Array Insn → Array Insn) (callArgs : Array VReg → Array (Loc × Loc))

/-- `emitBlocksWith`, noting the place of each block. -/
def placesWith (find : BlockId → Option Block) :
    List Block → Array Insn × Nat → Array Insn × List (BlockId × Place)
  | [], state => (state.1, [])
  | blk :: rest, state =>
    let next := rest.head?.map (·.id)
    let head := emitHeadWith f getL loadV storeV callArgs blk state
    let start := head.1.size
    let (code, places) := placesWith find rest (emitTermWith f getL loadV find blk.term next head)
    (code, (blk.id, start, next) :: places)

theorem placesWith_code (find : BlockId → Option Block) (l : List Block) (s : Array Insn × Nat) :
    (placesWith f getL loadV storeV callArgs find l s).1 =
      (emitBlocksWith f getL loadV storeV callArgs find l s).1 := by
  induction l generalizing s with
  | nil => rfl
  | cons b rest ih => exact ih _

variable {loadV storeV}

theorem blocks_extend (hl : LoadAppends loadV) (hs : StoreAppends storeV)
    (find : BlockId → Option Block) (l : List Block) (s : Array Insn × Nat) :
    ∃ q, (emitBlocksWith f getL loadV storeV callArgs find l s).1 = s.1 ++ q := by
  have h := emitBlocksWith_append f getL callArgs hl hs find l s.1 #[] s.2
  rw [Array.append_empty] at h
  exact ⟨_, congrArg Prod.fst h⟩

/-- What comes next starts with its label. -/
theorem blocks_label (hl : LoadAppends loadV) (hs : StoreAppends storeV)
    (find : BlockId → Option Block) (b : Block) (rest : List Block) (s : Array Insn × Nat) :
    ∃ q, (emitBlocksWith f getL loadV storeV callArgs find (b :: rest) s).1 =
      s.1 ++ (#[.label (blkLabel f b.id)] ++ q) := by
  have h := emitBlocksWith_append f getL callArgs hl hs find (b :: rest) s.1 #[] s.2
  rw [Array.append_empty] at h
  obtain ⟨q, hq⟩ := blocks_extend f getL callArgs hl hs find rest
    (emitBlockWith f getL loadV storeV callArgs find b (rest.head?.map (·.id)) (#[], s.2))
  have ht := emitTermWith_append f getL find hl b.term (rest.head?.map (·.id))
    (emitHeadWith f getL loadV storeV callArgs b (#[], s.2)).1 #[]
    (emitHeadWith f getL loadV storeV callArgs b (#[], s.2)).2
  rw [Array.append_empty] at ht
  obtain ⟨r, hr⟩ := emitHeadWith_first f getL callArgs hl hs b s.2
  refine ⟨r ++ (emitTermWith f getL loadV find b.term (rest.head?.map (·.id))
    (#[], (emitHeadWith f getL loadV storeV callArgs b (#[], s.2)).2)).1 ++ q, ?_⟩
  rw [congrArg Prod.fst h, emitBlocksWith, hq, emitBlockWith, congrArg Prod.fst ht, hr]
  simp only [Array.append_assoc]

/-- The terminator that `markedCode` puts in the place of the one of block `id`. -/
def mark (id : BlockId) (blk : Block) : Block :=
  if blk.id == id then { blk with term := .unreach } else blk

theorem mark_id (id : BlockId) (b : Block) : (mark id b).id = b.id := by
  unfold mark
  split
  all_goals rfl

/-- The first block with the id: up to its terminator, the code and the marked code are the same. -/
theorem places_lookup (hl : LoadAppends loadV) (hs : StoreAppends storeV)
    (find find' : BlockId → Option Block)
    (hfind : emitTermWith f getL loadV find' = emitTermWith f getL loadV find)
    (id : BlockId) (l : List Block) (s : Array Insn × Nat) :
    let code := (emitBlocksWith f getL loadV storeV callArgs find l s).1
    let marked := (emitBlocksWith f getL loadV storeV callArgs find' (l.map (mark id)) s).1
    match (placesWith f getL loadV storeV callArgs find l s).2.lookup id with
    | none => marked = code ∧ l.dropWhile (fun b => b.id != id) = []
    | some (start, next) => ∃ head b post, head.size = start ∧ (∃ q, code = head ++ q) ∧
        l.dropWhile (fun b => b.id != id) = b :: post ∧ next = post.head?.map (·.id) ∧
        ∃ q, marked = head ++ (#[.alu64Imm .mov .r0 1, .exit] ++
          match next with
          | none => #[]
          | some n => #[Insn.label (blkLabel f n)] ++ q) := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons b rest ih =>
    have hnext : ((rest.map (mark id)).head?.map (·.id)) = rest.head?.map (·.id) := by
      cases rest with
      | nil => rfl
      | cons c _ => exact congrArg some (mark_id id c)
    simp only [placesWith, List.map_cons, emitBlocksWith, emitBlockWith, hnext, hfind, List.lookup_cons]
    by_cases hb : b.id = id
    · subst hb
      simp only [beq_self_eq_true, mark, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
        not_false_eq_true, List.dropWhile_cons_of_neg]
      obtain ⟨q, hq⟩ := blocks_extend f getL callArgs hl hs find rest
        (emitTermWith f getL loadV find b.term (rest.head?.map (·.id))
          (emitHeadWith f getL loadV storeV callArgs b s))
      have ht := emitTermWith_append f getL find hl b.term (rest.head?.map (·.id))
        (emitHeadWith f getL loadV storeV callArgs b s).1 #[]
        (emitHeadWith f getL loadV storeV callArgs b s).2
      rw [Array.append_empty] at ht
      rw [congrArg Prod.fst ht, Array.append_assoc] at hq
      refine ⟨_, b, rest, rfl, ⟨_, hq⟩, rfl, rfl, ?_⟩
      · have hhead : emitHeadWith f getL loadV storeV callArgs { b with term := .unreach } s =
            emitHeadWith f getL loadV storeV callArgs b s := rfl
        have hun : ∀ next st, emitTermWith f getL loadV find .unreach next st =
            (st.1 ++ #[.alu64Imm .mov .r0 1, .exit], st.2) := fun _ _ => rfl
        rw [hhead, hun]
        cases rest with
        | nil => exact ⟨#[], rfl⟩
        | cons c rest =>
          obtain ⟨r, hr⟩ := blocks_label f getL callArgs hl hs find' (mark b.id c) (rest.map (mark b.id))
            ((emitHeadWith f getL loadV storeV callArgs b s).1 ++ #[.alu64Imm .mov .r0 1, .exit],
              (emitHeadWith f getL loadV storeV callArgs b s).2)
          refine ⟨r, ?_⟩
          rw [mark_id] at hr
          exact hr.trans (Array.append_assoc ..)
    · have hne : (id == b.id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hb)
      have hm : mark id b = b := by simp [mark, hb]
      have hd : (b :: rest).dropWhile (fun b => b.id != id) = rest.dropWhile (fun b => b.id != id) :=
        List.dropWhile_cons_of_pos (by simp [hb])
      simp only [hne, hm, hd]
      exact ih _
end

theorem loadVReg_appends (alloc : AllocResult) : LoadAppends (loadVReg alloc) := by
  intro v r p a
  unfold loadVReg
  split
  all_goals simp only [push_append, EmitAppend.emitConst64_append]

theorem storeVReg_appends (alloc : AllocResult) : StoreAppends (storeVReg alloc) := by
  intro v r p a
  unfold storeVReg
  repeat' split
  all_goals simp only [push_append]

/-- The emission of an edge reads only the parameters of its target. -/
theorem edge_congr (getL : VReg → Loc) (F G : BlockId → Option Block)
    (h : ∀ t, (F t).map (·.params) = (G t).map (·.params)) :
    isNoopEdgeWith getL F = isNoopEdgeWith getL G ∧
      emitEdgeMovesWith getL F = emitEdgeMovesWith getL G := by
  constructor
  · funext t args
    have ht := h t
    unfold isNoopEdgeWith
    cases hF : F t
    all_goals
      cases hG : G t
      all_goals simp_all
  · funext t args out
    have ht := h t
    unfold emitEdgeMovesWith
    cases hF : F t
    all_goals
      cases hG : G t
      all_goals simp_all

theorem emitTermWith_congr (f : Func) (getL : VReg → Loc)
    (loadV : VReg → Reg → Array Insn → Reg × Array Insn) (F G : BlockId → Option Block)
    (h : ∀ t, (F t).map (·.params) = (G t).map (·.params)) :
    emitTermWith f getL loadV F = emitTermWith f getL loadV G := by
  funext t next s
  unfold emitTermWith
  rw [(edge_congr getL F G h).1, (edge_congr getL F G h).2]

/-- The blocks by id, the last one with an id counts, as in `generateFuncCodeWithAlloc`. -/
def blockMap (l : List Block) : Std.HashMap BlockId Block := l.foldl (fun m b => m.insert b.id b) {}

theorem generate_eq (f : Func) (alloc : AllocResult) :
    generateFuncCodeWithAlloc f alloc =
      (emitBlocksWith f (getLoc alloc) (loadVReg alloc) (storeVReg alloc) (callArgMoves alloc)
        ((blockMap alloc.orderedBlocks.toList).get? ·) alloc.orderedBlocks.toList (#[], 0)).1 := by
  simp only [generateFuncCodeWithAlloc, generateFuncCodeWith, blockMap, ← Array.forIn_toList,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]

theorem blockMap_mark (id : BlockId) (l : List Block) (t : BlockId) :
    ((blockMap (l.map (mark id))).get? t).map (·.params) = ((blockMap l).get? t).map (·.params) := by
  unfold blockMap
  suffices ∀ (m m' : Std.HashMap BlockId Block),
      (m'.get? t).map (·.params) = (m.get? t).map (·.params) →
      (((l.map (mark id)).foldl (fun m b => m.insert b.id b) m').get? t).map (·.params) =
        ((l.foldl (fun m b => m.insert b.id b) m).get? t).map (·.params) from this _ _ rfl
  induction l with
  | nil => exact fun _ _ h => h
  | cons b rest ih =>
    intro m m' h
    refine ih _ _ ?_
    have hp : (mark id b).params = b.params := by
      unfold mark
      split
      all_goals rfl
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, mark_id] at h ⊢
    split
    · exact congrArg some hp
    · exact h

/-- The code of a function and the places of its terminators. -/
def emitOnce (fc : FuncCert) : Array Insn × List (BlockId × Place) :=
  let blocks := fc.alloc.orderedBlocks.toList
  let map := blockMap blocks
  placesWith fc.func (getLoc fc.alloc) (loadVReg fc.alloc) (storeVReg fc.alloc) (callArgMoves fc.alloc)
    (map.get? ·) blocks (#[], 0)

theorem emitOnce_code (fc : FuncCert) :
    (emitOnce fc).1 = generateFuncCodeWithAlloc fc.func fc.alloc :=
  (placesWith_code ..).trans (generate_eq ..).symm

/-- `termPc` from the noted place. `find` looks up the labels of the code, which has `size` instructions: where
the label of the next block is already further up, `termPc` measures from there. -/
def termPlace (f : Func) (find : String → Option Nat) (size : Nat) : Option Place → Nat
  | none => size - 2
  | some (start, next) =>
    match next.bind fun n => find (blockLabel f n) with
    | some pc => if pc < start then pc - 2 else start
    | none => start

theorem findLabelList_append (n : String) (a b : List Insn) :
    findLabelList n (a ++ b) = (findLabelList n a).or ((findLabelList n b).map (· + a.length)) := by
  induction a with
  | nil => cases h : findLabelList n b <;> simp [findLabelList, h]
  | cons i rest ih =>
    have hstep : ∀ o : Option Nat, ((findLabelList n rest).or (o.map (· + rest.length))).map (· + 1) =
        ((findLabelList n rest).map (· + 1)).or (o.map (· + (rest.length + 1))) := by
      intro o
      cases findLabelList n rest <;> cases o <;> simp [Nat.add_assoc]
    cases i
    case label m =>
      simp only [List.cons_append, findLabelList, ih, List.length_cons]
      split
      · rfl
      · exact hstep _
    all_goals
      simp only [List.cons_append, findLabelList, ih, List.length_cons]
      exact hstep _

theorem findLabelList_lt (n : String) (l : List Insn) (pc : Nat) (h : findLabelList n l = some pc) :
    pc < l.length := by
  induction l generalizing pc with
  | nil => cases h
  | cons i rest ih =>
    have hstep : (findLabelList n rest).map (· + 1) = some pc → pc < rest.length + 1 := by
      intro h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.succ_lt_succ (ih k hk)
    cases i
    case label m =>
      simp only [findLabelList] at h
      split at h
      · cases h
        exact Nat.succ_pos _
      · exact hstep h
    all_goals exact hstep h

/-- The place noted for a block is its `termPc`, and up to there the code is the marked code. -/
theorem termPc_eq_place (fc : FuncCert) (b : Block) :
    let code := generateFuncCodeWithAlloc fc.func fc.alloc
    termPc fc b = termPlace fc.func (findLabelIdx code) code.size ((emitOnce fc).2.lookup b.id) ∧
      code.toList.take (termPc fc b) = (markedCode fc b).toList.take (termPc fc b) := by
  intro code
  have h := places_lookup fc.func (getLoc fc.alloc) (callArgMoves fc.alloc) (loadVReg_appends fc.alloc)
    (storeVReg_appends fc.alloc) ((blockMap fc.alloc.orderedBlocks.toList).get? ·)
    ((blockMap (fc.alloc.orderedBlocks.toList.map (mark b.id))).get? ·)
    (emitTermWith_congr _ _ _ _ _ (blockMap_mark b.id _)) b.id fc.alloc.orderedBlocks.toList (#[], 0)
  have hm : markedCode fc b = (emitBlocksWith fc.func (getLoc fc.alloc) (loadVReg fc.alloc)
      (storeVReg fc.alloc) (callArgMoves fc.alloc)
      ((blockMap (fc.alloc.orderedBlocks.toList.map (mark b.id))).get? ·)
      (fc.alloc.orderedBlocks.toList.map (mark b.id)) (#[], 0)).1 := by
    have hg := generate_eq fc.func { fc.alloc with orderedBlocks := fc.alloc.orderedBlocks.map (mark b.id) }
    simp only [Array.toList_map] at hg
    exact hg
  rw [← generate_eq, ← hm] at h
  change (match (emitOnce fc).2.lookup b.id with | none => _ | some (start, next) => _) at h
  cases hp : (emitOnce fc).2.lookup b.id with
  | none =>
    rw [hp] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, by rw [h1]⟩
    simp only [termPc, termPcOf, h2, h1, termPlace]
    rfl
  | some place =>
    obtain ⟨start, next⟩ := place
    rw [hp] at h
    obtain ⟨head, b', post, hsize, ⟨q, hq⟩, hd, hnext, r, hr⟩ := h
    have hle : termPc fc b = termPlace fc.func (findLabelIdx code) code.size (some (start, next)) ∧
        termPc fc b ≤ head.size := by
      subst hnext hsize
      cases post with
      | nil =>
        have hs : termPc fc b = head.size := by simp [termPc, termPcOf, hd, hr]
        exact ⟨hs, Nat.le_of_eq hs⟩
      | cons n post =>
        have hl : ∀ id, blockLabel fc.func id = blkLabel fc.func id := fun _ => rfl
        have hc : findLabelIdx code (blkLabel fc.func n.id) =
            (findLabelList (blkLabel fc.func n.id) head.toList).or
              ((findLabelList (blkLabel fc.func n.id) q.toList).map (· + head.size)) := by
          unfold findLabelIdx
          rw [show code = head ++ q from hq, Array.toList_append, findLabelList_append, Array.length_toList]
        have hmk : findLabelIdx (markedCode fc b) (blkLabel fc.func n.id) =
            (findLabelList (blkLabel fc.func n.id) head.toList).or (some (head.size + 2)) := by
          unfold findLabelIdx
          rw [hr, Array.toList_append, findLabelList_append, Array.length_toList]
          simp [findLabelList, Nat.add_comm]
        simp only [termPc, termPcOf, hd, termPlace, List.head?_cons, Option.map_some, Option.bind_some, hl,
          hc, hmk]
        cases hh : findLabelList (blkLabel fc.func n.id) head.toList with
        | some pc =>
          have hlt := findLabelList_lt _ _ _ hh
          rw [Array.length_toList] at hlt
          simp only [Option.some_or, Option.getD_some, hlt, ↓reduceIte, true_and]
          omega
        | none =>
          cases findLabelList (blkLabel fc.func n.id) q.toList with
          | none => simp
          | some k =>
            simp
            omega
    refine ⟨hle.1, ?_⟩
    have hle' : termPc fc b ≤ head.toList.length := by
      rw [Array.length_toList]
      exact hle.2
    rw [show code = head ++ q from hq, hr, Array.toList_append, Array.toList_append,
      List.take_append_of_le_length hle', List.take_append_of_le_length hle']

/-- At `termPc` the comparison with the marked code always holds. -/
theorem emittedChecksAt_iff (fc : FuncCert) (bEquiv noDup : Bool) (b : Block) :
    let code := generateFuncCodeWithAlloc fc.func fc.alloc
    EmittedChecksAt fc code bEquiv noDup b ↔
      EmittedChecksFrom fc code bEquiv noDup b (termPc fc b) True := by
  intro code
  change EmittedChecksFrom fc code bEquiv noDup b (termPc fc b) (code.toList.take (termPc fc b) =
    (markedCode fc b).toList.take (termPc fc b)) ↔ _
  rw [eq_true (termPc_eq_place fc b).2]

end LeanSVM.Compiler.EmitOnce

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.EmitOnce."
