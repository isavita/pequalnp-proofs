# Six-input table 12604639589583310928

The minimum is **14 gates** for six ordinary Boolean inputs, binary AND and OR, and unary NOT. Each gate counts once and its output can be reused. [The exact theorem](CircuitMinimum.lean) gives both an explicit upper bound and a lower bound for every circuit computing the table.

To check the result, run `bash replay.sh /path/to/pequalnp-proofs --exact` from this directory. The script builds the sources with the proof repository’s pinned Lean 4.36.0 toolchain, prints the axioms of the exact theorem, and replays the final module with `leanchecker`. Each replay uses its own temporary directory. The full check compiles hundreds of modules.

## How the lower bound works

1. [A 14-gate circuit](proofs/Upper14.lean) computes the 64 table entries. The [binary-gate lower bound](proofs/PhysicalThirteen.lean) and the [NOT-gate lower bound](proofs/InversionLower.lean) imply that any circuit of size at most 13 would have exactly eleven binary gates and two NOT gates.
2. [A restriction to 48 rows](proofs/CheckedRestriction.lean) still needs eleven binary gates even when complements are free. The row mask is `0xffffffffcccccccc`, with bit `i` selecting row `i`.
3. The [exclusion proof](proofs/ExactLower.lean) rules out the remaining eleven-binary, two-NOT budget. The [checker](proofs/PriceTable.lean) verifies all successors of each of 8,219 circuit states. It closes branches by applying verified lower bounds on restricted rows, counting output drops, or reusing an earlier checked state.

## Smaller replays

The default `bash replay.sh /path/to/pequalnp-proofs` checks the [13-to-14 interval](Bounds.lean). The `--remaining` option checks an earlier [reduction to fifteen row restrictions](Remaining.lean). The exact proof uses the single restriction above together with lower bounds on smaller row sets.

For independent copies, the [product theorem](https://github.com/isavita/pequalnp-proofs/blob/8069a8e4d1642b6bb292d8bb1f9e0ec89c2913e6/lean/PEqualNP/Methods/TensorInversionComplexity.lean#L170) gives the exact minimum number of NOT gates with unrestricted AND and OR gates.
