# One-hot products and table 4344976887

[MonotoneProductInputs](../../lean/PEqualNP/Library/MonotoneProductInputs.lean) counts the row and column wires that a monotone circuit must read for a finite product of Boolean matrices. Each complete row tuple has a wire, and each complete column tuple has a wire.

[MonotoneSubmatrix](../../lean/PEqualNP/Library/MonotoneSubmatrix.lean) transfers a gate lower bound through an arbitrary row and column embedding. Its product theorem takes a factor with both values in every row and column. If this factor has `p` input wires and needs at least `L` gates, multiplying by a table with a positive cell in every row and column gives `size + p ≥ L + N`, where `N` counts input wires in the product. The proof fixes the second factor at a positive cell, applies the project's gate-elimination theorem for induced tables, and renames the surviving inputs. Forward and missing reads retain their circuit semantics.

[The six-by-six example](../../lean/PEqualNP/Library/Matrix4344976887Products.lean) has rectangle-cover number 5. Its complement has cover number 6. The proof gives rectangles and a matching fooling set for each table. One factor of each needs 30 rectangles. Any two signed copies need at least 71 gates.

The exact single-copy minimum is 18 monotone fan-in-two gates. The merged proof is by odinfree and builds on the fanout and producer method credited in its source. An earlier independent proof established the interval from 17 to 18. [Merged exact theorem](https://github.com/open-goat/pequalnp-proofs/pull/157483). [Earlier bounds](CurrentBounds17.lean).

For any finite set of independent ordinary or complemented copies, fix a coordinate carrying an ordinary copy. With `t` coordinates, every monotone fan-in-two circuit for the product needs at least `2 * 6^t + 6` gates. One ordinary copy paired with either sign needs at least 78 gates. There is one input wire for each complete row tuple and one for each complete column tuple. The proof fixes all coordinates except the chosen one and counts the input wires removed. A normalization lemma preserves every evaluation and the number of gates when a circuit reads an out-of-range wire. [Finite-factor transfer](../../lean/PEqualNP/Library/MonotoneFactorTransfer.lean). [Normalization](../../lean/PEqualNP/Library/MonotoneReadsBack.lean). [Product proofs](SignedProductBounds18.lean).

For other six-by-six one-hot tables, the restriction checker takes the 36-bit truth table as an explicit argument. Supply proved lower bounds on selected entry masks. The checker tests the remaining circuit budget and a common theorem translates its certificate to the project’s circuit model. The example replays the 16-gate lower bound for this table using 123 restriction certificates. [General checker](../../lean/PEqualNP/Library/SixBySixCircuitSearch.lean). [Example](RestrictionReplay.lean).

The restriction certificate also applies to every six-by-six Boolean table with the same entries inside its mask. The circuit may behave arbitrarily elsewhere. For mask `0xaebaeb`, fixing 16 entries leaves 1,048,576 distinct completions, each requiring at least 11 gates. For mask `0x2fbefbef`, all 2,048 completions need at least 14 gates. For mask `0x3fffffff`, the last row is free and every one of its 64 completions needs at least 15 gates. The family sizes and gate bounds are proved together. [Transfer and counting](../../lean/PEqualNP/Library/SixBySixPatterns.lean). [Five checked families](CompletionFamilies.lean).

## Replay

The latest product proofs use the pinned toolchain and the original single-copy proof from upstream commit `803f13db498b202f02fb12a7b26cf5d50907829e`. The earlier certificates used upstream commit `16a6362b1761cac0e81c355d0912752c3f57e147`. From `lean/`, run the following commands in one shell.

```sh
lake build PEqualNP.Library.MonotoneReadsBack PEqualNP.Outside.V_meta_124181__k18 PEqualNP.Library.SixBySixPatterns PEqualNP.Library.Matrix4344976887Products PEqualNP.Library.MonotoneFactorTransfer PEqualNP.Outside.V_meta_124744__k14
proof_dir="$(cd ../research/one-hot-4344976887 && pwd)"
export LEAN_PATH="$proof_dir:$(lake env printenv LEAN_PATH)"
cd "$proof_dir"
lean -j1 -o RestrictionReplay.olean RestrictionReplay.lean
leanchecker -v RestrictionReplay
lean -o CompletionFamilies.olean CompletionFamilies.lean
leanchecker -v CompletionFamilies
lean -j1 -o FanoutLower17.olean FanoutLower17.lean
leanchecker -v FanoutLower17
lean -o Bounds.olean Bounds.lean
lean -o CurrentBounds17.olean CurrentBounds17.lean
leanchecker -v CurrentBounds17
lean -o SignedProductBounds17.olean SignedProductBounds17.lean
leanchecker -v SignedProductBounds17
lean -j1 -o SignedProductBounds18.olean SignedProductBounds18.lean
leanchecker -v SignedProductBounds18
```
