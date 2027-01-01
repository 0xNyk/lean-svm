import LeanSVM.Compiler.ProgramEndToEnd

/-! The certificate-wide check for one call walks every block. When all ordered
    blocks are checked, each occurrence already checks its own live-after set. -/
namespace LeanSVM.Compiler.ValidateMachineFast

open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open ProgramRefinement ProgramBlockRefinement ProgramCallRefinement ProgramEndToEnd

private def backward (p : Program) (fc : FuncCert) (extra : Stmt → Bool) :
    List Stmt → List VReg → Bool
  | [], _ => true
  | s :: ss, live =>
    (if callLike s then extra s && checkCallRefinementAt p fc live s else stmtOk fc s live) &&
    backward p fc extra ss (liveBeforeStmt s live)

private theorem backward_append (p : Program) (fc : FuncCert) (l : List Stmt)
    (live : List VReg) (rest : List Stmt) :
    backward p fc (checkCallRefinement p fc) (l.reverse ++ rest) live =
      ((checkBodyWithCalls p fc l live).any (backward p fc (checkCallRefinement p fc) rest)) := by
  induction l generalizing rest with
  | nil => rfl
  | cons s ss ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih, checkBodyWithCalls]
    cases checkBodyWithCalls p fc ss live with
    | none => rfl
    | some mid =>
      simp only [Option.any_some, backward]
      change (checkStatement p fc s mid && _) = _
      cases h : checkStatement p fc s mid <;> simp

private theorem call_eq (s t : Stmt) (hs : callLike s = true) :
    (t == s) = true ↔ t = s := by
  cases s <;> simp [callLike] at hs
  all_goals cases t <;> simp <;> first
    | rfl
    | change (_ == _ && (_ == _ && _ == _)) = true ↔ _; simp
    | change (_ == _ && (_ == _ && (_ == _ && _ == _))) = true ↔ _; simp

private theorem occurs (s : Stmt) (hs : callLike s = true) (l : List Stmt) (live : List VReg)
    (h : s ∈ l) : liveAftersIn s l live ≠ [] := by
  induction l generalizing live with
  | nil => contradiction
  | cons t ts ih =>
    rw [liveAftersIn]
    by_cases ht : (t == s) = true
    · simp [ht]
    · simp only [ht]
      exact ih _ ((List.mem_cons.mp h).resolve_left (fun e => ht ((call_eq s t hs).mpr e.symm)))

private theorem checked (p : Program) (fc : FuncCert) (s : Stmt) (hs : callLike s = true)
    (l : List Stmt) (live : List VReg)
    (h : backward p fc (fun _ => true) l live = true) :
    ∀ x ∈ liveAftersIn s l live, checkCallRefinementAt p fc x s = true := by
  induction l generalizing live with
  | nil => simp [liveAftersIn]
  | cons t ts ih =>
    rw [backward, Bool.and_eq_true] at h
    intro x hx
    rw [liveAftersIn, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · next he =>
        have ht := (call_eq s t hs).mp he
        subst t
        simp at hx
        subst x
        simpa [hs] using h.1
      · contradiction
    · exact ih _ h.2 x hx

private theorem backward_true (p : Program) (fc : FuncCert) (extra : Stmt → Bool)
    (l : List Stmt) (live : List VReg) :
    backward p fc extra l live = true ↔
      backward p fc (fun _ => true) l live = true ∧
      ∀ s ∈ l, callLike s = true → extra s = true := by
  induction l generalizing live with
  | nil => simp [backward]
  | cons s ss ih =>
    simp only [backward, Bool.and_eq_true, ih, List.forall_mem_cons]
    cases h : callLike s <;> simp [Bool.and_eq_true, and_assoc, and_left_comm]

def localBlock (p : Program) (fc : FuncCert) (b : Block) : Bool :=
  let live := blockLiveOut fc b
  live.all (vregLocValid (fcBase fc) (fcTotal fc) fc.alloc) &&
    backward p fc (fun _ => true) b.stmts.toList.reverse live

theorem localBlock_all (p : Program) (fc : FuncCert) :
    (∀ b ∈ fc.alloc.orderedBlocks.toList, localBlock p fc b = true) ↔
      ∀ b ∈ fc.alloc.orderedBlocks.toList, checkBlockWithCalls p fc b = true := by
  have eq (b : Block) : checkBlockWithCalls p fc b = true ↔
      localBlock p fc b = true ∧
      ∀ s ∈ b.stmts.toList.reverse, callLike s = true → checkCallRefinement p fc s = true := by
    have e := backward_append p fc b.stmts.toList (blockLiveOut fc b) []
    rw [List.append_nil] at e
    have e' : (checkBodyWithCalls p fc b.stmts.toList (blockLiveOut fc b)).isSome =
        backward p fc (checkCallRefinement p fc) b.stmts.toList.reverse (blockLiveOut fc b) := by
      rw [e]
      cases checkBodyWithCalls p fc b.stmts.toList (blockLiveOut fc b) <;> rfl
    simp only [checkBlockWithCalls, e', localBlock, Bool.and_eq_true,
      backward_true p fc (checkCallRefinement p fc), and_assoc]
  refine ⟨fun h b hb => (eq b).mpr ⟨h b hb, ?_⟩, fun h b hb => ((eq b).mp (h b hb)).1⟩
  intro s hm hs
  have hne : callLiveAfters fc s ≠ [] := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (occurs s hs _ (blockLiveOut fc b) hm)
    exact List.ne_nil_of_mem (show x ∈ callLiveAfters fc s from List.mem_flatMap.mpr ⟨b, hb, hx⟩)
  simp only [checkCallRefinement, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true]
  refine ⟨hne, ?_⟩
  intro x hx
  obtain ⟨a, ha, hla⟩ := List.mem_flatMap.mp hx
  exact checked p fc s hs a.stmts.toList.reverse (blockLiveOut fc a)
    (Bool.and_eq_true_iff.mp (h a ha)).2 x hla

end LeanSVM.Compiler.ValidateMachineFast
