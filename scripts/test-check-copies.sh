#!/usr/bin/env bash
# `scripts/check_copies.lean` refuses what it is there to refuse (`lean-svm#289`).
# The modules, one with a forged proof, are written to build/ and belong to no library.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
dir="$root/build/test-check-copies"
mkdir -p "$dir"
cd "$dir"

# A theorem `dup : 2 = 2` whose proof is `rfl` at the given number; 3 is wrong and skips the kernel.
theorem_module() {
  cat <<LEAN
import Lean
open Lean Elab Command
run_cmd liftCoreM do
  withOptions (·.setBool \`debug.skipKernelTC $2) do
    let two := mkRawNatLit 2
    addDecl <| .thmDecl {
      name := \`dup, levelParams := [], type := mkApp3 (mkConst \`\`Eq [1]) (mkConst \`\`Nat) two two
      value := mkApp2 (mkConst \`\`Eq.refl [1]) (mkConst \`\`Nat) (mkRawNatLit $1) }
LEAN
}
theorem_module 3 true > Forged.lean
theorem_module 2 false > Good.lean
cp Good.lean Again.lean
echo 'theorem same : True := trivial' > Proved.lean
echo 'axiom same : True' > Assumed.lean
echo 'axiom same : True' > AssumedToo.lean
echo 'def same : Nat := 1' > Defined.lean
cp Defined.lean DefinedToo.lean
modules="Forged Good Again Proved Assumed AssumedToo Defined DefinedToo"

# Each pair is one module that imports two.
pair() { printf 'import %s\nimport %s\n' "$2" "$3" > "$1.lean"; modules="$modules $1"; }
pair TwoGood Good Again
pair ForgedFirst Forged Good
pair ForgedLast Good Forged
pair AxiomFirst Assumed Proved
pair AxiomLast Proved Assumed
pair TwoAxioms Assumed AssumedToo
printf 'import Defined\nimport DefinedToo\n' > TwoDefs.lean  # does not compile, see below

# `lake env` gives the toolchain of this repository.
in_dir() { (cd "$root" && lake env bash -c 'cd "$1" && shift && LEAN_PATH="$1" "${@:2}"' _ "$dir" "$dir" "$@"); }
for m in $modules; do
  in_dir lean -o "$m.olean" "$m.lean"
done

expect() { # module, exit code, text in the output
  local out code=0
  out=$(in_dir lean --run "$root/scripts/check_copies.lean" "$1" 2>&1) || code=$?
  if [ "$code" != "$2" ] || ! grep -qF -- "$3" <<< "$out"; then
    echo "FAIL: $1: exit $code, expected $2 and '$3':" >&2
    echo "$out" >&2
    exit 1
  fi
  echo "  [OK] $1: $3"
}
expect TwoGood 0 "0 refused"
expect ForgedFirst 1 "the kernel refuses the proof in Forged"
expect ForgedLast 1 "the kernel refuses the proof in Forged"
expect AxiomFirst 1 "same: axiom in Assumed, theorem in Proved"
expect AxiomLast 1 "same: theorem in Proved, axiom in Assumed"
expect TwoAxioms 1 "same: axiom in Assumed, axiom in AssumedToo"
# A target with no compiled module.
expect Absent 1 "Absent"
# Two definitions of one name cannot be imported at all.
if out=$(in_dir lean TwoDefs.lean 2>&1) || ! grep -qF "already contains 'same'" <<< "$out"; then
  echo "FAIL: two definitions of one name were imported: $out" >&2
  exit 1
fi
echo "  [OK] TwoDefs: import refused"
echo "[CHECK-COPIES TEST PASSED]"
