#!/usr/bin/env bash
set -eu

proof_dir="$(cd -- "$(dirname -- "$0")" && pwd)"
cd "$proof_dir/../../lean"
lake build PEqualNP.Defs PEqualNP.Library.MonotoneSignalClosure PEqualNP.Library.OrGateSynthesis
project_path="$(lake env printenv LEAN_PATH)"
build_dir="$(mktemp -d)"
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir:$project_path"

replay() {
  local src="$1" name
  name="$(basename "$src" .lean)"
  lean -j1 --root="$(dirname -- "$src")" -o "$build_dir/$name.olean" "$src"
  leanchecker -v "$name"
}

for name in FastCoverage ProducerRosterFull RawSignalCharge FastRosterBridge SignalPriceRules; do
  replay "$proof_dir/$name.lean"
done
for src in "$proof_dir"/signal-prices/*.lean; do
  replay "$src"
done
replay "$proof_dir/SignalPriceRoster.lean"
