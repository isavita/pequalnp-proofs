#!/bin/sh
set -eu
repo=$(CDPATH= cd -- "$1" && pwd)
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
base=$(cd "$repo/lean" && lake env printenv LEAN_PATH)
prefix=$(cd "$repo/lean" && lake env lean --print-prefix)
build=$(mktemp -d "${TMPDIR:-/tmp}/one-not-1876247781.XXXXXX")
trap 'rm -rf -- "$build"' EXIT
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$build:$base"
cd "$source"
while IFS= read -r module; do
  "$prefix/bin/lean" -j1 -s 131072 -o "$build/$module.olean" "$module.lean"
done < modules.txt
for module in Bounds RootLedger CheckedSignedBranch GridCornerApplication GridRootSplit CircuitSupportLedger GridRuntimeRoots; do
  "$prefix/bin/leanchecker" -v "$module"
done
