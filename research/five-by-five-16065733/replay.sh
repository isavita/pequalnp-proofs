#!/bin/sh
set -eu
repo=$(CDPATH= cd -- "$1" && pwd)
shift
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
library=$(CDPATH= cd -- "$source/../../lean" && pwd)
base=$(cd "$repo/lean" && lake env printenv LEAN_PATH)
prefix=$(cd "$repo/lean" && lake env lean --print-prefix)
build=$(mktemp -d "${TMPDIR:-/tmp}/five-by-five-16065733.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
  set -- Bounds12 RemainingStarts PEqualNP.Methods.FiveByFiveTensorPowers
fi
export LEAN_PATH="$build:$base"
python3 - "$repo" "$source" "$library" "$build" "$@" <<'PYCODE'
from pathlib import Path
import re, sys
repo, source, library, build = map(Path, sys.argv[1:5])
order = (source / "modules.txt").read_text().splitlines()
stock = repo / "lean/.lake/build/lib/lean/PEqualNP"
overlay = build / "PEqualNP"
overlay.mkdir()
for source_file in stock.iterdir():
    if source_file.name not in ("Library","Methods"):
        (overlay / source_file.name).symlink_to(source_file, target_is_directory=source_file.is_dir())
for scope in ("Library","Methods"):
    actual = stock / scope
    local = overlay / scope
    local.mkdir()
    if actual.is_dir():
        for item in actual.iterdir():
            if item.stem not in ("OneHotTensorProfiles","FiveByFiveTensorPowers"):
                (local / item.name).symlink_to(item, target_is_directory=item.is_dir())
required = set()
def include(name):
    if name in required:
        return
    if name not in order:
        raise SystemExit(f"Unknown proof module {name}")
    required.add(name)
    path = (library / (name.replace(".", "/") + ".lean")) if "." in name else (source / (name + ".lean"))
    for dep in re.findall(r"^import (\S+)", path.read_text(), re.M):
        if dep in order:
            include(dep)
for name in sys.argv[5:]:
    include(name)
(build / "selected.txt").write_text("".join(name + "\n" for name in order if name in required))
PYCODE
while IFS= read -r module; do
  case "$module" in
    PEqualNP.*) relative=$(echo "$module" | tr . /); srcroot=$library ;;
    *) relative=$module; srcroot=$source ;;
  esac
  echo "Checking $module"
  "$prefix/bin/lean" -j1 -s 131072 -R "$srcroot" -o "$build/$relative.olean" "$srcroot/$relative.lean"
done < "$build/selected.txt"
for module do
  "$prefix/bin/leanchecker" -v "$module"
done
