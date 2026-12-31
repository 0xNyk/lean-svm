import LeanSVM.Verify.CpiSafePda
import LeanSVM.Verify.AskHandler

/-!
# The entry that asks another program (`lean-svm#302`)

`AskHandler.entry` makes one call and goes on with what the called program left. Up to the call it is a `Handler`
(`AskHandler.toHandler`). After the call it makes no other, so what the call left does not matter here.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeAsk

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite
open LeanSVM.Compiler LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeRaw LeanSVM.Verify.CpiSafeSeeds
open LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.CpiSafePda LeanSVM.Verify.HandlerContract LeanSVM.Verify.Query
open LeanSVM.Compiler.CpiClear

private theorem scalar_blind {α : Type} (act : Scalar α) : Blind act.run := fun g s => by
  rw [act.valid, act.valid]
  cases act.eval <;> rfl

private theorem stores_blind {done : SolanaM Unit} (blind : Blind done) :
    ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words), Blind (wordStoresN k ps fs done) := by
  have words : ∀ (base : Ptr) (fs : Contract.Words) {next : SolanaM Unit}, Blind next →
      Blind (wordStores base fs next) := by
    intro base fs
    induction fs with
    | nil => exact fun next => next
    | cons f rest ih => exact fun next => Blind.bind (storeU64_blind _ _ _) fun _ => ih next
  intro k
  induction k with
  | zero => exact fun _ _ => blind
  | succ r ih => exact fun ps fs => words _ _ (ih _ _)

/-- **An entry of an `AskHandler`** whose `call` is the same at every slot. `reads`: what it reads after the call makes
no call. -/
theorem entry_runsSame (C : Input → Clear) (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    {k m n : Nat} {len : UInt64} {α β γ δ : Type} (h : UInt64 → AskHandler k m (Fin n) len α β γ δ)
    (call : BoundCpiSpecExt (Fin n) α β) (same : ∀ now, (h now).call = call) (small : n < 2 ^ 64)
    (stack : AllocBound.frameTop callDepthCpi + need call ≤ (STACK_MEM_HI - 40).toNat)
    (safe : ∀ now, (h now).toHandler.toUpdateN.Safe) (bounded : ∀ now, (h now).toHandler.toUpdateN.Bounded)
    (sized : ∀ a slot new, Sized call a slot new)
    (shown : ∀ a slot new p, SignerShown p (CallSigner.ofSeeds (call.signer a slot new)))
    (reads : ∀ now a new p,
      Blind ((VerifiedHandler.guardedRead (h now).answerSpecs (h now).errAlias [] ((h now).answer a new)).run p))
    (dupErr : UInt64) :
    RunsSameGuarded C (AskHandler.entry h getClockSlot dupErr) := by
  refine parsed_runsSame C clock_quiet (fun _ top => clock_run top (by decide) (by decide) (by decide)) id
    (fun now => (h now).toHandler) _ small safe bounded (fun x _ now a new p => ?_) dupErr
  intro s standing
  refine same_bind (same_blind (quiet_blind (pubkeyEq_quiet _ _)) s) fun self t ran => ?_
  rw [pubkeyEq_eval_ext] at ran
  cases ran
  refine ⟨rfl, same_bind (same_blind (quiet_blind (require_quiet _ _)) s) fun _ t ran => ?_⟩
  have kept : t = s := by
    unfold SolanaM.require at ran
    split at ran <;> cases ran
    rfl
  subst kept
  refine ⟨rfl, guardedAfter_then (same now ▸ toAfter_guardedAfter (covers x) (sized a _ new) (by decide) stack p
    (shown a _ new p)) ?_ _ standing⟩
  refine Blind.bind (reads now a new p) fun g => Blind.bind (scalar_blind _) fun d => ?_
  rw [emitTargets_valid]
  exact stores_blind (fun _ _ => rfl) _ _ _

end LeanSVM.Verify.CpiSafeAsk

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeAsk."
