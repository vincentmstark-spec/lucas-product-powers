#!/usr/bin/env bash
# Local, read-only with respect to the source files. Lean writes its build outputs.
set -euo pipefail
if [[ $# -lt 1 || $# -gt 2 || ( $# -eq 2 && "$2" != "--prebuilt" ) ]]; then
  echo "usage: bash verify-lucas.sh /path/to/suranyi-lean [--prebuilt]" >&2
  exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
dep=$(cd -- "$1" && pwd -P)
cd "$dep"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
if [[ "${2:-}" != "--prebuilt" ]]; then
  lake build OAI.NumberTheory.Beal.SpectralBound.Inequality \
    OAI.NumberTheory.Beal.Cyclic.Bridge OAI.NumberTheory.Beal.Cyclic.LocalEstimate \
    OAI.NumberTheory.Beal.Cyclic.Score OAI.NumberTheory.Beal.Cyclic.PrimeSum \
    OAI.NumberTheory.Beal.Numerics OAI.NumberTheory.Beal.Jets.Peel
fi
deps=$(lake env printenv LEAN_PATH)
# Make relative Lake search paths absolute before returning to the note directory.
export LEAN_PATH="$here:$(python3 -c 'import os,sys; print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p))' "$deps")"
cd "$here"
mods=(LucasSpectral LucasArithmetic LucasProduct)
sha256sum LucasSpectral.lean LucasArithmetic.lean LucasProduct.lean
for mod in "${mods[@]}"; do
  echo "Compiling $mod"
  lean -o "$mod.olean" "$mod.lean"
done
for mod in "${mods[@]}"; do
  echo "Replaying $mod"
  leanchecker --verbose "$mod"
  echo "$mod accepted"
done
