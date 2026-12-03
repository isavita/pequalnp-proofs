# Exact gate count for table 5577210073

The least size of a monotone AND/OR circuit on the six-by-six one-hot table 5577210073 is **18 gates**. The input has twelve free wires, one for each row and column. The statement requires the circuit to read only earlier wires and agrees with the posted model on unary gates, repeated operands, empty gates, and the output wire. [Full Lean statement and final proof](Exact5577210073.lean). [Explicit circuit](../Upper18.lean).

The lower bound classifies normalized circuits with at most 17 gates. The completeness proof covers 278 initial cases. The resulting candidates reduce to 120 families. For each family, the proof checks the necessary OR resources and excludes the remaining ways to share signals. Both finite classifications feed the final universal lower bound. [Root coverage](AllRootCases.lean). [Family exclusions](AllFamilyCases.lean).

## Replay

The archive contains the complete transitive Lean sources, their build order and a SHA-256 digest for each source. The companion script compiles those sources, checks the final axiom report, and replays the final module with Lean's kernel checker. The original run reported only `propext`, `Classical.choice`, and `Quot.sound`. [Source archive](proof-sources.tar.gz). [Replay script](replay.py). [Kernel transcript](verification.txt).

Use a pequalnp-proofs checkout with the locked Lean 4.36 and mathlib dependencies available. The source baseline is [the upstream commit](https://github.com/open-goat/pequalnp-proofs/tree/9e534d3fda5fa3aff179379368143bb744180911). Run this command from the directory containing the archive and script. The work directory preserves successfully compiled modules between runs.

```sh
python3 replay.py /path/to/pequalnp-proofs --work /path/to/empty-work-directory --jobs 1
```

The archive contains 1570 Lean source modules. Its SHA-256 is `39167298fa4d693958bc79658afabb85968910a146146db6b504154e78774083`. The script accepts `--fresh` to replay all imports of the final theorem.

## Restricting a larger table

Choose any six distinct rows and six distinct columns in a larger one-hot Boolean table. If the induced entries agree with table 5577210073, every monotone fan-in-two circuit for the larger table needs at least 18 gates. More precisely, add one gate to that lower bound for each OR gate reading an input outside the selected rows and columns. An OR gate touching two deleted inputs counts once. The proof allows any ordering of the selected rows and columns. [Exact-table transfer](Subtable5577210073.lean).

The general restriction theorem applies between any two finite table sizes. The smaller table must have both a true and a false entry. [General theorem](../../../lean/PEqualNP/Library/OneHotSubtableRestriction.lean).

To replay the example in a checkout of this research branch, first run the exact proof replay above with `--work`. Set `project` to the absolute checkout path and `build` to its completed replay directory. The commands below use the same pinned compiler and dependencies.

```sh
cd "$project/lean"
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
prefix="$(lake env lean --print-prefix)"
cp PEqualNP/Library/CircuitInputRestriction.lean PEqualNP/Library/OneHotSubtableRestriction.lean "$build/PEqualNP/Library/"
cp "$project/research/one-hot-5577210073/exact/Subtable5577210073.lean" "$build/"
cd "$build"
"$prefix/bin/lean" -j1 -o PEqualNP/Library/CircuitInputRestriction.olean PEqualNP/Library/CircuitInputRestriction.lean
"$prefix/bin/lean" -j1 -o PEqualNP/Library/OneHotSubtableRestriction.olean PEqualNP/Library/OneHotSubtableRestriction.lean
"$prefix/bin/lean" -j1 -o Subtable5577210073.olean Subtable5577210073.lean
"$prefix/bin/leanchecker" -v Subtable5577210073
```
