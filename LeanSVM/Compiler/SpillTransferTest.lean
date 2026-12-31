/-
  LeanSVM.Compiler.SpillTransferTest
  Kernel-verified regression tests for `spillBinTransfer` and `checkSpillStmtRange` on
  `callerBox _ _ .hdrSafe + ixBound _ _ l h` (`aeyakovenko/lean-svm#110`:
  `Percolator.Matcher.entrypoint` `copyAllowedMarketsLoop`).

  Every test compiles purely in the Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`).
-/
import LeanSVM.Compiler.SpillCell
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.SpillTransfer.Tests

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.SpillReachability

/-! ### 1. Positive `spillBinTransfer` Tests (`callerBox .hdrSafe + ixBound`) -/

theorem callerBox_hdrSafe_add_ixBound_matcher_site :
    spillBinTransfer .add64 (.callerBox true 10040 .hdrSafe) (.ixBound 36 1 0 56) =
      .callerBox true 9984 .hdrSafe := rfl

theorem ixBound_add_callerBox_hdrSafe_symm :
    spillBinTransfer .add64 (.ixBound 36 1 0 56) (.callerBox true 10040 .hdrSafe) =
      .callerBox true 9984 .hdrSafe := rfl

theorem callerBox_hdrSafe_dirty_add_ixBound :
    spillBinTransfer .add64 (.callerBox false 64 .hdrSafe) (.ixBound 36 1 0 56) =
      .callerBox false 8 .hdrSafe := rfl

/-! ### 2. Negative `spillBinTransfer` Tests (Oversized / Invalid Bounds / Wrong Op) -/

theorem callerBox_hdrSafe_add_ixBound_eq_bound_rejected :
    spillBinTransfer .add64 (.callerBox true 56 .hdrSafe) (.ixBound 36 1 0 56) = .unknown := rfl

theorem callerBox_hdrSafe_add_ixBound_over_bound_rejected :
    spillBinTransfer .add64 (.callerBox true 40 .hdrSafe) (.ixBound 36 1 0 56) = .unknown := rfl

theorem ixBound_add_callerBox_hdrSafe_over_bound_rejected :
    spillBinTransfer .add64 (.ixBound 36 1 0 56) (.callerBox true 56 .hdrSafe) = .unknown := rfl

theorem callerBox_hdrSafe_sub_ixBound_rejected :
    spillBinTransfer .sub64 (.callerBox true 10040 .hdrSafe) (.ixBound 36 1 0 56) = .unknown := rfl

theorem callerBox_hdrSafe_add_ixBound_neg_lo_rejected :
    spillBinTransfer .add64 (.callerBox true 10040 .hdrSafe) (.ixBound 36 1 (-1) 56) = .unknown := rfl

theorem callerBox_hdrSafe_add_ixBound_inverted_bounds_rejected :
    spillBinTransfer .add64 (.callerBox true 10040 .hdrSafe) (.ixBound 36 1 57 56) = .unknown := rfl

/-! ### 3. Statement-Level Regression: `v20 = v0 + v13` then `store.b8 v20 0 v15` -/

private def matcherCopyEnv (boxBytes : Nat) : SpillEnv :=
  { entries := [
      (0, .callerBox true boxBytes .hdrSafe),
      (13, .ixBound 36 1 0 56),
      (15, .range 0 255)
    ] }

private def matcherAddStmt : Stmt := .binOp .add64 20 0 13
private def matcherStoreStmt : Stmt := .store .b8 20 0 15

theorem matcher_copy_store_accepted :
    let sp : Int := 0x200001000
    let frameLo : Int := 0x200000000
    let pre := matcherCopyEnv 10040
    let mid := spillStmtEnvRange sp sp frameLo 0 pre matcherAddStmt true true
    checkSpillStmtRange sp sp frameLo 0 pre mid matcherAddStmt true true = true ∧
      checkSpillStmtRange sp sp frameLo 0 mid mid matcherStoreStmt true true = true := by
  decide

theorem matcher_copy_store_oversized_rejected :
    let sp : Int := 0x200001000
    let frameLo : Int := 0x200000000
    let pre := matcherCopyEnv 56
    let mid := spillStmtEnvRange sp sp frameLo 0 pre matcherAddStmt true true
    checkSpillStmtRange sp sp frameLo 0 mid mid matcherStoreStmt true true = false := by
  decide

theorem matcher_copy_store_tail_overflow_rejected :
    let sp : Int := 0x200001000
    let frameLo : Int := 0x200000000
    let pre := matcherCopyEnv 60
    let mid := spillStmtEnvRange sp sp frameLo 0 pre matcherAddStmt true true
    checkSpillStmtRange sp sp frameLo 0 mid mid matcherStoreStmt true true = false := by
  decide

/-! ### 4. A loop that counts up over the accounts from account 4 on (`aeyakovenko/lean-svm#299`)

Register 1 is the cursor, 2 the counter, 3 the number of accounts from account 4 on. -/

private def upEnv (cursor counter left : SpillVal) : SpillEnv := { entries := [(1, cursor), (2, counter), (3, left)] }
/-- The head of the loop, and the environment in front of it. -/
private def head : SpillEnv :=
  upEnv (.accWalk false .any) (.accIdx (.up 4 18446744073709551615) false false) (.accRem 4 16)
private def before (account start idx : Nat) : SpillEnv :=
  upEnv (.accWalk false (.fixed account 0 false)) (.const (UInt64.ofNat start)) (.accRem idx 16)

theorem up_enters : checkWalkEdgeRem (before 4 0 4) head = true := by decide
/-- The cursor is at another account than the counter says. -/
theorem up_other_cursor_rejected : checkWalkEdgeRem (before 3 0 4) head = false := by decide
theorem up_other_start_rejected : checkWalkEdgeRem (before 4 1 4) head = false := by decide
theorem up_other_count_rejected : checkWalkEdgeRem (before 4 0 3) head = false := by decide

/-- One more account is there when the counter is below the number of accounts from its own base on, and only then. -/
theorem up_below_count :
    (spillRefineBranch head (.brCmp .ult 2 3 0 #[] 0 #[]) true true).get 1 = .accWalk false .inBounds := rfl
theorem up_not_below_count :
    (spillRefineBranch head (.brCmp .ult 2 3 0 #[] 0 #[]) false true).get 1 = .accWalk false .atEnd := rfl
theorem up_below_other_count :
    (spillRefineBranch (upEnv (.accWalk false .any) (.accIdx (.up 4 16) false false) (.accRem 3 16))
      (.brCmp .ult 2 3 0 #[] 0 #[]) true true).get 1 = .accWalk false .any := rfl
theorem up_below_const :
    (spillRefineBranch head (.brCmpImm .ult 2 16 0 #[] 0 #[]) true true).get 1 = .accWalk false .any ∧
      (spillRefineBranch head (.brCmpImm .ult 2 16 0 #[] 0 #[]) true true).get 2 =
        .accIdx (.up 4 15) false false := ⟨rfl, rfl⟩

/-- The counter goes on only after the comparison, and it is a number for every other rule. -/
theorem up_next :
    spillBinTransfer .add64 (.accIdx (.up 4 15) false true) (.const 1) = .accIdx (.up 4 16) true false := rfl
theorem up_next_unchecked :
    spillBinTransfer .add64 (.accIdx (.up 4 15) false false) (.const 1) = .range 1 16 := rfl
theorem up_offset : spillBinTransfer .mul64 (.accIdx (.up 4 15) false true) (.const 56) = .range 0 840 := rfl

/-! ### 5. The upper bound of a count -/

/-- A comparison of one count bounds every count. -/
theorem count_bounds_all :
    let env := upEnv (.accCountGe 4 18446744073709551615) (.accRem 2 18446744073709551615)
      (.accRem 4 18446744073709551615)
    let env' := spillRefineBranch env (.brCmpImm .ule 3 16 0 #[] 0 #[]) true true
    env'.get 1 = .accCountGe 4 20 ∧ env'.get 2 = .accRem 2 18 ∧ env'.get 3 = .accRem 4 16 := ⟨rfl, rfl, rfl⟩
theorem count_other_side_unbounded :
    let env := upEnv .unknown .unknown (.accRem 4 18446744073709551615)
    (spillRefineBranch env (.brCmpImm .ule 3 16 0 #[] 0 #[]) false true).get 3 = .accRem 4 18446744073709551615 :=
  rfl

/-- A call to another program, with an array of `count` account infos in a buffer that has room for 16. -/
private def callKeeps (count : SpillVal) : Bool :=
  syscallKeepsCell 0x200001000
    { entries := [(1, .regionPtr 131072 258040 131072 131072), (2, .regionPtr 131072 258040 257144 257144),
        (3, count)] }
    "sol_invoke_signed_c" #[1, 2, 3]

theorem call_bounded_count : callKeeps (.accRem 4 16) = true := by decide
theorem call_unbounded_count_rejected : callKeeps (.accRem 4 18446744073709551615) = false := by decide
theorem call_too_many_rejected : callKeeps (.accRem 4 17) = false := by decide

/-! ### 6. The step to the next account, written in place (lean-svm#285, lean-svm#303) -/

private def stepEnv (cursor size : SpillVal) : SpillEnv :=
  { entries := [(1, cursor), (2, size), (3, .accWalk false (.atEndIx 9))] }
private def stepBy (cursor size : SpillVal) : SpillVal :=
  (spillStmtEnvRange 0 0 0 0 (stepEnv cursor size) (.binOp .add64 4 1 2) true true).get 4
private def stepEight (cursor known : SpillVal) : SpillVal :=
  (spillStmtEnvRange 0 0 0 0 (stepEnv cursor known) (.binImm .add64 4 1 8) true true).get 4

theorem step_size : spillBinTransfer .add64 (.acc0 (.fixedDataLen 1 0)) (.const 10343) = .acc0 (.stride 1 false) := rfl
theorem step_size_rounded :
    spillBinTransfer .and64 (.acc0 (.stride 1 false)) (.const 0xfffffffffffffff8) = .acc0 (.stride 1 true) := rfl
theorem step_first : stepBy (.inputPtr 8 8) (.acc0 (.stride 0 true)) = .accWalk false (.fixed 1 9 false) := rfl
theorem step_named :
    stepBy (.accWalk false (.fixed 1 12 true)) (.acc0 (.stride 1 true)) = .accWalk false (.fixed 2 12 false) := rfl
/-- The size of another account, and a size that is not rounded, lead to no account. -/
theorem step_other_size_rejected :
    stepBy (.accWalk false (.fixed 1 0 true)) (.acc0 (.stride 0 true)) = .unknown := rfl
theorem step_unrounded_rejected :
    stepBy (.accWalk false (.fixed 1 0 true)) (.acc0 (.stride 1 false)) = .unknown := rfl
theorem step_copy :
    stepEight (.accWalk false (.fixed 1 0 false)) (.acc0 (.state 1 false)) = .accWalk false (.fixed 2 9 false) := rfl
/-- Eight bytes on is the next account only after a copy, and only after a copy of this one. -/
theorem step_no_copy_rejected :
    stepEight (.accWalk false (.fixed 1 0 false)) (.acc0 (.state 1 true)) =
      .accWalkOff (.fixed 1 0 false) 8 := rfl
theorem step_other_copy_rejected :
    stepEight (.accWalk false (.fixed 1 0 false)) (.acc0 (.state 0 false)) =
      .accWalkOff (.fixed 1 0 false) 8 := rfl

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillTransfer.Tests.")

end LeanSVM.Compiler.SpillTransfer.Tests
