#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
project=${1:-$(git -C "$here" rev-parse --show-toplevel)}
cd "$project/lean"
lake build PEqualNP.Defs
stock=$(lake env printenv LEAN_PATH)
work=$(mktemp -d "${TMPDIR:-/tmp}/six-input-128114.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
cp "$here"/proofs/*.lean "$here/Bounds.lean" "$here/Remaining.lean" "$here/CircuitMinimum.lean" "$work/"
cd "$work"
export LEAN_PATH="$work:$stock"
while IFS= read -r module; do
  lean -j1 -s 131072 -o "$module.olean" "$module.lean"
done < "$here/modules.txt"
lean -j1 -o Bounds.olean Bounds.lean
leanchecker -v Bounds
cat > Audit.lean <<'LEAN'
import Bounds
#print axioms SixInput128114.checked_range
LEAN
lean Audit.lean
if [[ ${2:-} == --remaining ]]; then
  while IFS= read -r module; do
    lean -j1 -s 131072 -o "$module.olean" "$module.lean"
  done < "$here/remaining-modules.txt"
  leanchecker -v Remaining
fi
if [[ ${2:-} == --exact ]]; then
  while IFS= read -r module; do
    lean -j1 -s 131072 -o "$module.olean" "$module.lean"
  done < "$here/exact-modules.txt"
  leanchecker -v CircuitMinimum
fi
