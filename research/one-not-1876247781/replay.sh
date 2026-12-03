#!/bin/sh
set -eu
repo=$(CDPATH= cd -- "$1" && pwd)
shift
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
base=$(cd "$repo/lean" && lake env printenv LEAN_PATH)
prefix=$(cd "$repo/lean" && lake env lean --print-prefix)
build=$(mktemp -d "${TMPDIR:-/tmp}/one-not-1876247781.XXXXXX")
trap 'rm -rf -- "$build"' EXIT
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$build:$base"
cd "$source"
if [ "$#" -eq 0 ]; then
  set -- Bounds RootLedger CheckedSignedBranch GridCornerApplication GridRootSplit CircuitSupportLedger GridRuntimeRoots GridExceptions RemainingMoves SampledCofactors ProjectionFinderExample OneHotRestriction ProductRestrictionExample
fi
python3 - "$build/modules.txt" "$@" <<'PYTHON'
from pathlib import Path
import sys

order = Path("modules.txt").read_text().splitlines()
available = set(order)
required = set()
def include(name):
    if name in required:
        return
    if name not in available:
        raise SystemExit("Unknown proof module " + name)
    required.add(name)
    for line in Path(name + ".lean").read_text().splitlines():
        if line.startswith("import "):
            for module in line.split()[1:]:
                if module in available:
                    include(module)

for name in sys.argv[2:]:
    include(name)
Path(sys.argv[1]).write_text("".join(module + chr(10) for module in order if module in required))
PYTHON
while IFS= read -r module; do
  "$prefix/bin/lean" -j1 -s 131072 -o "$build/$module.olean" "$module.lean"
done < "$build/modules.txt"
for module do
  "$prefix/bin/leanchecker" -v "$module"
done
