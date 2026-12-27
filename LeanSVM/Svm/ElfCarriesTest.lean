import LeanSVM.Svm.ElfCarries
import LeanSVM.Verify.WitnessAuto

/-!
# `EndAccepted` alone does not bound account growth (`lean-svm#173`)

So `goesThrough` of `ElfCarries` asks for `LengthsOk`, and `lengthsOk_of_noCalls` only covers a run without calls.

The program P calls Q with account A read-only and account B writable, and puts its array of account infos inside B's
data, where Q can write. Q overwrites the length in A's info. The call hands A back 20000 bytes long, which nothing
checks for a read-only account. P then writes the same number into A's own length, and `EndAccepted` compares with what
the call handed back. A started empty, so it grew by more than 10240 bytes.

Solana refuses such a call, because the array of infos lies in the input region (`svm-runner/tests/model_gaps.rs`).
The model does not yet (`lean-svm#267`).
-/

set_option autoImplicit false

namespace LeanSVM.Svm.ElfCarriesTest

open LeanSVM LeanSVM.Verify LeanSVM.Svm

private def P : Pubkey := ⟨1, 0, 0, 0⟩
private def Q : Pubkey := ⟨2, 0, 0, 0⟩
private def ka : Pubkey := ⟨3, 0, 0, 0⟩
private def kb : Pubkey := ⟨4, 0, 0, 0⟩
private def chain : Chain := WitnessAuto.mkChain 0
  [{ key := ka, owner := P, lamports := 1000000, data := ByteArray.empty },
   { key := kb, owner := Q, lamports := 1000000, data := ByteArray.mk (Array.replicate 200 0) }]
private def metas : List TxAccMeta := [{ key := ka, isWritable := true }, { key := kb, isWritable := true }]

private def put (mem : UInt64 → UInt8) (p v : UInt64) : UInt64 → UInt8 :=
  fun a => if a - p < 8 then ((v >>> ((a - p) * 8)) &&& 0xff).toUInt8 else mem a

/-- What the call hands back as A's length, whether Solana's checks as `EndAccepted` has them pass, and A's
length at the end. -/
def run : Option (List (List Nat) × Bool × UInt64) :=
  let specs := txAccSpecs chain metas []
  let a := accPtr ACC_MEM_LO specs 0
  let b := accPtr ACC_MEM_LO specs 1
  let infos := b + 88
  let ix : UInt64 := 0x200000000
  let am := ix + 64
  let prog := ix + 128
  let start := serializeTx chain metas [] ByteArray.empty P
  let m := start.mem
  -- the instruction for Q: B writable, A read-only
  let m := put (put (put (put (put m ix prog) (ix + 8) am) (ix + 16) 2) (ix + 24) 0) (ix + 32) 0
  let m := put m prog 2
  let m := put (put (put (put m am (b + 8)) (am + 8) 1) (am + 16) (a + 8)) (am + 24) 0
  -- two account infos, inside B's data
  let info := fun (m : UInt64 → UInt8) (at_ slot : UInt64) (len flags : UInt64) =>
    put (put (put (put (put (put (put m at_ (slot + 8)) (at_ + 8) (slot + 72)) (at_ + 16) len)
      (at_ + 24) (slot + 88)) (at_ + 32) (slot + 40)) (at_ + 40) 0) (at_ + 48) flags
  let m := info m infos a 0 0
  let m := info m (infos + 56) b 200 0x100
  let callee : VerifyCpiHandler := fun mem _ => (0, put mem (infos + 16) 20000)
  match sysInvokeSignedC ix infos 2 0 0 { start with mem := m, cpiHandler := callee } with
  | .err _ _ => none
  | .ok _ s =>
    -- the program then writes the same length into A's slot
    let post := { s with mem := put s.mem (a + 80) 20000 }
    let lens := post.cpiCalls.map fun c => c.returned.map (·.data.length)
    some (lens, decide (EndAccepted chain metas [] P post), post.readU64 (a + 80))

#guard run == some ([[20000, 200]], true, 20000)

end LeanSVM.Svm.ElfCarriesTest
