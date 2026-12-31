import LeanSVM.Compiler.CpiSafe
import LeanSVM.Compiler.CpiPriv
import LeanSVM.Verify.CpiInvokeClear
import LeanSVM.Verify.CpiSafeSeeds
import LeanSVM.Verify.PassedCallForward
import LeanSVM.Verify.Hygiene

/-!
# A call that hands on the accounts after the declared ones, under the guard (`lean-svm#299`)

`passedBody_same`: the two loops over the further accounts do not look at the handler, and the call they build shows
accounts of the input only. A loop reads an account that the parse has not checked, so what it finds there is a premise
on the state (`Further`), which holds of every parsed input.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeBound

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeClear
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler.RuntimeCpiPrivacy LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.CpiSafeSeeds
open LeanSVM.Verify.PassedCall

/-- The run from `s` is the same under the guard. -/
def Same [GuardCode] (C : Clear) {α : Type} (act : SolanaM α) (s : SvmState) : Prop :=
  act { s with cpiHandler := guardHandler C s.cpiHandler } = setHandler (guardHandler C s.cpiHandler) (act s)

/-- An account of the input as a call reads it, by the runtime's record of it: the input has room for it and for
what it may grow by, and its length now is at most that. -/
structure InputAccount (s : SvmState) (a : AccountView) : Prop where
  low : ACC_MEM_LO.toNat ≤ a.toNat
  recorded : ∃ cs, cpiSlotAt s.callerSlots (a + ABI.accLamportsOffset) = some cs ∧
    a.toNat + 88 + cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64 ∧
    (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat

/-- The key and the owner of a recorded account lie in the input. -/
theorem InputAccount.keys {s : SvmState} {a : AccountView} (account : InputAccount s a) :
    KeyShown (AccountView.keyPtr a) ∧ KeyShown (AccountView.ownerPtr a) := by
  obtain ⟨cs, _, room, _⟩ := account.recorded
  have low := account.low
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have key : (AccountView.keyPtr a).toNat = a.toNat + 8 := by
    change (a + 8).toNat = _
    rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have owner : (AccountView.ownerPtr a).toNat = a.toNat + 40 := by
    change (a + 40).toNat = _
    rw [UInt64.toNat_add, show (40 : UInt64).toNat = 40 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold KeyShown
  omega

/-! ## The further accounts -/

/-- A walk over the `k` accounts from `cur` on finds accounts of the input, up to the first that repeats an earlier
one: there `requireNonDup` stops the call. -/
def Further (s : SvmState) : Nat → AccountView → Prop
  | 0, _ => True
  | k + 1, cur => ACC_MEM_LO.toNat ≤ cur.toNat ∧ (s.mem cur = ABI.nonDupMarker →
      InputAccount s cur ∧ ∀ next, AccountView.nextCursor cur s = .ok next s → Further s k next)

/-- The account input of `t` is that of `s`. -/
def SameInput (s t : SvmState) : Prop := ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a

theorem SameInput.length {s t : SvmState} (same : SameInput s t) {a : AccountView} (low : ACC_MEM_LO.toNat ≤ a.toNat)
    (high : a.toNat + 88 ≤ 2 ^ 64) : t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
  have field : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  refine LeanSVM.Verify.MemBytes.readU64_congr fun k small => same _ ?_
  rw [u64_add_ofNat_toNat_noWrap (by omega), field]
  omega

theorem InputAccount.high {s : SvmState} {a : AccountView} (account : InputAccount s a) : a.toNat + 88 ≤ 2 ^ 64 := by
  obtain ⟨_, _, high, _⟩ := account.recorded
  omega

theorem SameInput.next {s t u : SvmState} (same : SameInput s t) {a next : AccountView} (account : InputAccount s a)
    (run : AccountView.nextCursor a t = .ok next u) : u = t ∧ AccountView.nextCursor a s = .ok next s := by
  obtain ⟨stays, value⟩ := (nextCursor_ok_iff ..).mp run
  refine ⟨stays, (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩⟩
  rw [value, same.length account.low account.high, show t.readU8 a = s.readU8 a from same a account.low]

theorem InputAccount.of_same {s t : SvmState} {a : AccountView} (account : InputAccount s a) (same : SameInput s t)
    (slots : t.callerSlots = s.callerSlots) : InputAccount t a := by
  obtain ⟨cs, found, room, length⟩ := account.recorded
  exact ⟨account.low, cs, slots ▸ found, room, by rw [same.length account.low account.high]; exact length⟩

theorem Further.of_same {s t : SvmState} (same : SameInput s t) (slots : t.callerSlots = s.callerSlots) :
    ∀ {k : Nat} {cur : AccountView}, Further s k cur → Further t k cur
  | 0, _, _ => trivial
  | _ + 1, cur, ⟨low, rest⟩ => ⟨low, fun marked => by
      obtain ⟨account, later⟩ := rest ((same cur low).symm.trans marked)
      exact ⟨account.of_same same slots, fun next run => (later next (same.next account run).2).of_same same slots⟩⟩

theorem SameInput.trans {s t u : SvmState} (first : SameInput s t) (second : SameInput t u) : SameInput s u :=
  fun a h => (second a h).trans (first a h)

private theorem slot_at {infos : Ptr} {i stride : UInt64} (lt : i < 16) (small : stride.toNat ≤ 56)
    (room : infos.toNat + 16 * 56 < 2 ^ 64) :
    (infos + i * stride).toNat = infos.toNat + i.toNat * stride.toNat := by
  have few : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp lt
  have mul : i.toNat * stride.toNat ≤ 15 * 56 := Nat.mul_le_mul (by omega) small
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (a := i.toNat * _) (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem next_index {i : UInt64} (lt : i < 16) : (i + 1).toNat = i.toNat + 1 := by
  have few : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp lt
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem next_slot (infos stride i : UInt64) : infos + (i + 1) * stride = infos + i * stride + stride := by
  rw [UInt64.add_mul, UInt64.one_mul, UInt64.add_assoc]

/-- The accounts that both loops go over. -/
def walked (s : SvmState) : Nat → AccountView → List AccountView
  | 0, _ => []
  | k + 1, cur => cur :: match AccountView.nextCursor cur s with
    | .ok next _ => walked s k next
    | .err _ _ => []

theorem walked_step {s : SvmState} {k : Nat} {cur next : AccountView}
    (run : AccountView.nextCursor cur s = .ok next s) : walked s (k + 1) cur = cur :: walked s k next := by
  simp only [walked, run]

/-- What a finished loop over the infos did. -/
theorem passInfos_walked {s : SvmState} (cur : AccountView) (infos : Ptr) (i n : UInt64)
    (few : n.toNat ≤ 16) (room : infos.toNat + 56 * n.toNat ≤ ACC_MEM_LO.toNat) :
    ∀ t u : SvmState, SameInput s t → Further s (n.toNat - i.toNat) cur →
      passInfos cur infos i n t = .ok () u →
      writeInfosList (infos + i * 56) (walked s (n.toNat - i.toNat) cur) t = .ok () u ∧ SameInput s u ∧
        (walked s (n.toNat - i.toNat) cur).length = n.toNat - i.toNat ∧
        ∀ a ∈ walked s (n.toNat - i.toNat) cur, InputAccount s a ∧ s.mem a = ABI.nonDupMarker := by
  have small : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  fun_induction passInfos cur infos i n with
  | case1 cur i lt below ih =>
    intro t u same further run
    have less := UInt64.lt_iff_toNat_lt.mp below
    obtain ⟨m, count⟩ : ∃ m, n.toNat - i.toNat = m + 1 := ⟨n.toNat - i.toNat - 1, by omega⟩
    have later : n.toNat - (i + 1).toNat = m := by
      rw [next_index lt]
      omega
    rw [count] at further ⊢
    rw [later] at ih
    obtain ⟨⟨⟩, t1, full, run1⟩ := (bind_ok_iff ..).mp run
    obtain ⟨marked, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp full
    obtain ⟨⟨⟩, t2, wrote, run2⟩ := (bind_ok_iff ..).mp run1
    obtain ⟨next, t3, moved, run3⟩ := (bind_ok_iff ..).mp run2
    have mark := (same cur further.1).symm.trans marked
    obtain ⟨account, rest⟩ := further.2 mark
    have at_ := slot_at (infos := infos) (stride := 56) lt (by decide) (by omega)
    rw [show (56 : UInt64).toNat = 56 from rfl] at at_
    have same2 : SameInput s t2 := same.trans fun a high =>
      (writeAccountInfo_ok_spec _ cur t1 t2 (by omega) wrote).2.2.2.2.2.2.2.2.2.2.2 a fun inside => by
        unfold inSpanNat at inside
        omega
    obtain ⟨rfl, moves⟩ := same2.next account moved
    obtain ⟨written, sameU, len, all⟩ := ih next t3 u same2 (rest next moves) run3
    rw [walked_step moves]
    refine ⟨(bind_ok_iff ..).mpr ⟨_, _, wrote, ?_⟩, sameU, by rw [List.length_cons, len], fun a member => ?_⟩
    · rw [← next_slot]
      exact written
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨account, mark⟩
      · exact all a member
  | case2 cur i lt past =>
    intro t u same _ run
    have : n.toNat - i.toNat = 0 := by
      have := mt UInt64.lt_iff_toNat_lt.mpr past
      omega
    rw [this]
    cases run
    exact ⟨rfl, same, rfl, fun _ h => nomatch h⟩
  | case3 cur i past =>
    intro t u same _ run
    have : n.toNat - i.toNat = 0 := by
      have := mt UInt64.lt_iff_toNat_lt.mpr past
      have : (16 : UInt64).toNat = 16 := rfl
      omega
    rw [this]
    cases run
    exact ⟨rfl, same, rfl, fun _ h => nomatch h⟩

/-- The loop over the metas goes over the same accounts: none of them repeats an earlier one. -/
theorem passMetas_walked {s : SvmState} (cur : AccountView) (metas : Ptr) (i n : UInt64)
    (few : n.toNat ≤ 16) (room : metas.toNat + 16 * n.toNat ≤ ACC_MEM_LO.toNat) :
    ∀ t u : SvmState, SameInput s t →
      (∀ a ∈ walked s (n.toNat - i.toNat) cur, InputAccount s a ∧ s.mem a = ABI.nonDupMarker) →
      passMetas cur metas i n t = .ok () u →
      writeMetasList (metas + i * 16) ((walked s (n.toNat - i.toNat) cur).map fun a => (a, 0, 0)) t = .ok () u := by
  have small : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  fun_induction passMetas cur metas i n with
  | case1 cur i lt below ih =>
    intro t u same all run
    have less := UInt64.lt_iff_toNat_lt.mp below
    obtain ⟨m, count⟩ : ∃ m, n.toNat - i.toNat = m + 1 := ⟨n.toNat - i.toNat - 1, by omega⟩
    have later : n.toNat - (i + 1).toNat = m := by
      rw [next_index lt]
      omega
    rw [count] at all ⊢
    rw [later] at ih
    obtain ⟨⟨⟩, t2, wrote, run2⟩ := (bind_ok_iff ..).mp run
    obtain ⟨next, t3, moved, run3⟩ := (bind_ok_iff ..).mp run2
    obtain ⟨account, mark⟩ := all cur List.mem_cons_self
    have at_ := slot_at (infos := metas) (stride := 16) lt (by decide) (by omega)
    rw [show (16 : UInt64).toNat = 16 from rfl] at at_
    have same2 : SameInput s t2 := same.trans fun a high =>
      (writeMeta_ok_spec _ cur 0 0 t t2 (by omega) wrote).2.2.2.2.2.2.2 a fun inside => by
        unfold inSpanNat at inside
        omega
    obtain ⟨rfl, moves⟩ := same2.next account moved
    rw [walked_step moves] at all ⊢
    have written := ih next t3 u same2 (fun a member => all a (List.mem_cons_of_mem _ member)) run3
    refine (bind_ok_iff ..).mpr ⟨_, _, wrote, ?_⟩
    rw [← next_slot]
    exact written
  | case2 cur i lt past =>
    intro t u _ _ run
    have : n.toNat - i.toNat = 0 := by
      have := mt UInt64.lt_iff_toNat_lt.mpr past
      omega
    rw [this]
    cases run
    rfl
  | case3 cur i past =>
    intro t u _ _ run
    have : n.toNat - i.toNat = 0 := by
      have := mt UInt64.lt_iff_toNat_lt.mpr past
      have : (16 : UInt64).toNat = 16 := rfl
      omega
    rw [this]
    cases run
    rfl

theorem nextCursor_blind (a : AccountView) : Blind (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor
  refine (loadU8_blind _).bind fun _ => ?_
  split
  · exact (dataLen_blind a).bind fun _ => Blind.pure _
  · exact Blind.pure _

theorem requireNonDup_blind (a : AccountView) (err : UInt64) : Blind (AccountView.requireNonDup a err) := by
  unfold AccountView.requireNonDup
  refine (loadU8_blind _).bind fun _ => ?_
  unfold SolanaM.require
  split
  · exact Blind.pure ()
  · exact fun _ _ => rfl

theorem passInfos_blind (cur : AccountView) (infos : Ptr) (i n : UInt64) : Blind (passInfos cur infos i n) := by
  fun_induction passInfos cur infos i n with
  | case1 cur i _ _ ih =>
    exact (requireNonDup_blind _ _).bind fun _ => (writeAccountInfo_blind _ _).bind fun _ =>
      (nextCursor_blind _).bind fun next => ih next
  | case2 => exact Blind.pure ()
  | case3 => exact Blind.pure ()

theorem passMetas_blind (cur : AccountView) (metas : Ptr) (i n : UInt64) : Blind (passMetas cur metas i n) := by
  fun_induction passMetas cur metas i n with
  | case1 cur i _ _ ih =>
    exact (writeMeta_blind _ _ _ _).bind fun _ => (nextCursor_blind _).bind fun next => ih next
  | case2 => exact Blind.pure ()
  | case3 => exact Blind.pure ()

/-! ## The call -/

variable [GuardCode] {C : Clear}

theorem blind_step {γ δ : Type} {act : SolanaM γ} {next : γ → SolanaM δ} (blind : Blind act) (s : SvmState)
    (rest : ∀ a t, act s = .ok a t → Same C (next a) t) : Same C (act >>= next) s := by
  change SolanaM.bind act next _ = setHandler _ (SolanaM.bind act next s)
  unfold SolanaM.bind
  rw [blind _ s]
  cases result : act s with
  | err c t => rfl
  | ok a t =>
    have after := rest a t result
    unfold Same at after
    rw [blind.kept result] at after
    exact after

theorem prefill_same {infos : Ptr} {acc : AccountView} {done : SolanaM Unit} :
    ∀ (k : Nat), infos.toNat + 56 * k ≤ STACK_MEM_HI.toNat → ∀ s : SvmState,
      (∀ t, t = { s with mem := t.mem } →
        (∀ x, (x.toNat < infos.toNat ∨ infos.toNat + 56 * k ≤ x.toNat) → t.mem x = s.mem x) → Same C done t) →
      Same C (prefill infos acc k done) s := by
  intro k
  induction k with
  | zero => exact fun _ s rest => rest s rfl fun _ _ => rfl
  | succ k ih =>
    intro le s rest
    refine blind_step (writeAccountInfo_blind _ _) s fun _ v wrote => ?_
    have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have at_ : (infos + UInt64.ofNat (56 * k)).toNat = infos.toNat + 56 * k :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have spec := writeAccountInfo_ok_spec _ acc s v (by omega) wrote
    have first : v = { s with mem := v.mem } := by
      cases wrote
      rfl
    refine ih (by omega) v fun t only kept => rest t (by rw [first] at only; exact only) fun x outside =>
      (kept x (by omega)).trans (spec.2.2.2.2.2.2.2.2.2.2.2 x fun inside => ?_)
    unfold inSpanNat at inside
    omega

/-- **The body of a call that hands accounts on runs the same under the guard**, if the call it builds is clear:
`more` are the accounts it hands on. -/
theorem passedBody_same {ι : Type} {reserve : UInt64} {program : AccountView} {ixBuf ixLen : UInt64}
    {entries : BoundEntries ι} {p : Query.Cursor ι} {max : Nat} {groups count : Ptr} {w : SvmState}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * (entries.list.length + max) ≤ reserve.toNat)
    (room : reserve.toNat ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (few : p.rest.count.toNat ≤ max ∧ p.rest.count.toNat ≤ 16)
    (headers : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (further : Further w p.rest.count.toNat p.rest.start)
    (clear : ∀ (more : List AccountView) (v u : SvmState) (call : CpiCallArgs),
      more.length = p.rest.count.toNat → (∀ a ∈ more, InputAccount w a) →
      v.stackSp = w.stackSp → v.callerSlots = w.callerSlots → SameInput w v →
      (∀ x, w.stackSp.toNat ≤ x.toNat → v.mem x = w.mem x) →
      CpiInvokeSpec v u call program ⟨ixBuf, ixLen⟩ (toMetaEntries p entries.list ++ more.map fun a => (a, 0, 0))
        (toAccountViews p entries.list ++ more) →
      call.ixPtr = w.stackSp - reserve → call.seedsPtr = groups → call.seedsLen = count →
      u.readU64 (call.ixPtr + 8) = call.ixPtr + 40 →
      u.readU64 (call.ixPtr + 16) = UInt64.ofNat (entries.list.length + more.length) →
      C u.mem (call.inv u)) :
    Same C (passedBody reserve program ixBuf ixLen entries p max groups count) w := by
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have gapAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨many, manyEq⟩ : ∃ k, k = p.rest.count.toNat := ⟨_, rfl⟩
  have countEq : p.rest.count = UInt64.ofNat many := by rw [manyEq, UInt64.ofNat_toNat]
  rw [← manyEq] at few further clear
  unfold passedBody
  refine blind_step (stackAlloc_blind _) w fun buf s3 alloc => ?_
  obtain ⟨bufEq, rfl⟩ := SvmStep.ok.inj (alloc.symm.trans (stackAlloc_ok_ext w reserve aligned))
  have base : buf.toNat = w.stackSp.toNat - reserve.toNat := by
    rw [bufEq]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have off : (buf + entries.infosOff + UInt64.ofNat (16 * max)).toNat =
      buf.toNat + 40 + 16 * (entries.list.length + max) := by
    rw [entries.infosOffEq, UInt64.add_assoc, ← UInt64.ofNat_add, u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have loopAt : (buf + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56).toNat =
      buf.toNat + 40 + 16 * (entries.list.length + max) + 56 * entries.list.length := by
    have product : (entries.num * 56).toNat = 56 * entries.list.length := by
      rw [entries.numEq, UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := entries.list.length)
        (by omega)]
      change entries.list.length * 56 % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    rw [u64_add_toNat_noWrap (by omega), off, product]
  have metaAt : (buf + entries.infosOff).toNat = buf.toNat + 40 + 16 * entries.list.length := by
    rw [entries.infosOffEq, u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  refine prefill_same max (by omega) _ fun s4 s4only s4kept => ?_
  have s4above (x : Ptr) (live : w.stackSp.toNat ≤ x.toNat) : s4.mem x = w.mem x := s4kept x (Or.inr (by omega))
  rw [entries.infosValid]
  refine blind_step (writeInfosList_blind _ _) s4 fun _ s5 declaredInfos => ?_
  refine blind_step (passInfos_blind _ _ _ _) s5 fun _ s6 looped => ?_
  rw [entries.metasValid]
  refine blind_step (writeMetasList_blind _ _) s6 fun _ s7 declaredMetas => ?_
  refine blind_step (passMetas_blind _ _ _ _) s7 fun _ s8 loopedMetas => ?_
  refine blind_step (writeInstruction_blind _ _ _ _ _ _) s8 fun _ s9 instruction => ?_
  have viewsLen : (toAccountViews p entries.list).length = entries.list.length := List.length_map _
  have metasLen : (toMetaEntries p entries.list).length = entries.list.length := List.length_map _
  have declared : ∀ a ∈ toAccountViews p entries.list, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64 := by
    intro a member
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    exact headers e inside
  have input5 : SameInput w s5 := fun x high => by
    refine ((writeInfosList_ok_spec _ _ s4 s5 (by omega) declared declaredInfos).2.2.2.2.2.2 x fun inside => ?_).trans
      (s4above x (by omega))
    unfold inSpanNat at inside
    omega
  have manyNat : p.rest.count.toNat - (0 : UInt64).toNat = many := by
    rw [← manyEq]
    rfl
  obtain ⟨tailInfos, input6, len, all⟩ := passInfos_walked p.rest.start _ 0 p.rest.count (by omega) (by omega) s5 s6
    input5 (by rw [manyNat]; exact further) looped
  rw [manyNat] at tailInfos len all
  have input7 : SameInput w s7 := input6.trans fun x high => by
    have at40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    refine (writeMetasList_ok_spec _ _ s6 s7 (by omega) declaredMetas).2.2.2.2.2.2 x fun inside => ?_
    unfold inSpanNat at inside
    omega
  have tailMetas := passMetas_walked p.rest.start _ 0 p.rest.count (by omega) (by omega) s7 s8 input7
    (by rw [manyNat]; exact all) loopedMetas
  rw [manyNat] at tailMetas
  generalize walked w many p.rest.start = more at tailInfos len all tailMetas
  have none56 (q : UInt64) : q + 0 * 56 = q := by simp
  have none16 (q : UInt64) : q + 0 * 16 = q := by simp
  rw [none56] at tailInfos
  rw [none16] at tailMetas
  have metaAddr : buf + 40 + UInt64.ofNat entries.list.length * 16 = buf + entries.infosOff := by
    rw [entries.infosOffEq, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.add_assoc,
      UInt64.mul_comm (UInt64.ofNat entries.list.length)]
    rfl
  have wholeInfos : writeInfosList (buf + entries.infosOff + UInt64.ofNat (16 * max))
      (toAccountViews p entries.list ++ more) s4 = .ok () s6 := by
    rw [infos_append, viewsLen, ← entries.numEq]
    exact (bind_ok_iff ..).mpr ⟨_, _, declaredInfos, tailInfos⟩
  have wholeMetas : writeMetasList (buf + 40) (toMetaEntries p entries.list ++ more.map fun a => (a, 0, 0)) s6 =
      .ok () s8 := by
    rw [metas_append, metasLen, metaAddr]
    exact (bind_ok_iff ..).mpr ⟨_, _, declaredMetas, tailMetas⟩
  have viewsAll : (toAccountViews p entries.list ++ more).length = entries.list.length + many := by
    rw [List.length_append, viewsLen, len]
  have metasAll : (toMetaEntries p entries.list ++ more.map fun a => (a, (0 : UInt8), (0 : UInt8))).length =
      entries.list.length + many := by
    rw [List.length_append, metasLen, List.length_map, len]
  have numEq : entries.num + p.rest.count = UInt64.ofNat (entries.list.length + many) := by
    rw [entries.numEq, countEq, ← UInt64.ofNat_add]
  have infosAddr : buf + entries.infosOff + UInt64.ofNat (16 * max) =
      buf + UInt64.ofNat (40 + 16 * (entries.list.length + many + (max - many))) := by
    rw [entries.infosOffEq, UInt64.add_assoc, ← UInt64.ofNat_add]
    congr 2
    omega
  rw [numEq] at instruction ⊢
  have marshalled : marshal ⟨buf, buf + UInt64.ofNat (40 + 16 * (entries.list.length + many + (max - many))),
      UInt64.ofNat (entries.list.length + many), groups, count⟩ program ⟨ixBuf, ixLen⟩
      (toMetaEntries p entries.list ++ more.map fun a => (a, 0, 0)) (toAccountViews p entries.list ++ more)
      { { s4 with stackSp := w.stackSp } with stackSp := buf } = .ok () s9 := by
    have same4 : ({ { s4 with stackSp := w.stackSp } with stackSp := buf } : SvmState) = s4 := by
      have : s4.stackSp = buf := by
        rw [s4only]
        exact bufEq.symm
      rw [← this]
    rw [same4]
    unfold marshal
    refine (bind_ok_iff ..).mpr ⟨_, s6, by rw [← infosAddr]; exact wholeInfos, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨_, s8, wholeMetas, ?_⟩
    rw [metasAll]
    exact instruction
  have spec := (marshal_spec (gap := max - many) (s := { s4 with stackSp := w.stackSp }) (u := s9) (buf := buf)
    (groups := groups) (count := count) (program := program) (ix := ⟨ixBuf, ixLen⟩)
    (entries := toMetaEntries p entries.list ++ more.map fun a => (a, 0, 0))
    (views := toAccountViews p entries.list ++ more)
    (by
      rw [metasAll, viewsAll]
      change _ ≤ w.stackSp.toNat
      omega)
    (by
      change w.stackSp.toNat ≤ _
      omega)
    (fun a member => (List.mem_append.mp member).elim (declared a) fun inside =>
      ⟨(all a inside).1.low, (all a inside).1.high⟩)
    (by rw [metasAll, viewsAll]; exact marshalled)).1
  rw [metasAll, viewsAll] at spec
  obtain ⟨_, _, _, _, _, metasField, numField, _⟩ := writeInstruction_ok_spec _ _ _ _ _ _ s8 s9 (by omega) instruction
  have shown := clear more { s4 with stackSp := w.stackSp } s9 _ len (fun a inside => (all a inside).1) rfl
    (by rw [s4only]) (fun a high => s4above a (by omega)) s4above spec bufEq rfl rfl metasField
    (by rw [len]; exact numField)
  rw [← infosAddr] at shown
  have same := invoke_same buf (buf + entries.infosOff + UInt64.ofNat (16 * max))
    (UInt64.ofNat (entries.list.length + many)) groups count (guardHandler C s9.cpiHandler) s9 (ite_eq_left shown)
  change SolanaM.bind _ _ _ = setHandler _ (SolanaM.bind _ _ s9)
  unfold SolanaM.bind
  rw [same]
  cases sysInvokeSignedC buf (buf + entries.infosOff + UInt64.ofNat (16 * max))
      (UInt64.ofNat (entries.list.length + many)) groups count s9 with
  | err c w => rfl
  | ok rc w =>
    simp only [setHandler, SolanaM.require]
    split <;> rfl

end LeanSVM.Verify.CpiSafeBound

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeBound."
