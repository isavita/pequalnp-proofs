# One-hot products and table 4344976887

[MonotoneProductInputs](../../lean/PEqualNP/Library/MonotoneProductInputs.lean) counts the row and column wires that a monotone circuit must read for a finite product of Boolean matrices. Each complete row tuple has a wire, and each complete column tuple has a wire.

[MonotoneSubmatrix](../../lean/PEqualNP/Library/MonotoneSubmatrix.lean) transfers a gate lower bound through an arbitrary row and column embedding. Its product theorem takes a factor with both values in every row and column. If this factor has `p` input wires and needs at least `L` gates, multiplying by a table with a positive cell in every row and column gives `size + p ≥ L + N`, where `N` counts input wires in the product. The proof fixes the second factor at a positive cell, applies the project's gate-elimination theorem for induced tables, and renames the surviving inputs. Forward and missing reads retain their circuit semantics.

[The six-by-six example](../../lean/PEqualNP/Library/Matrix4344976887Products.lean) has rectangle-cover number 5. Its complement has cover number 6. The proof gives rectangles and a matching fooling set for each table. One factor of each needs 30 rectangles. Any two signed copies need at least 71 gates.

The single-copy minimum is either 17 or 18 monotone fan-in-two gates. The witness has 18 gates and reads only earlier wires. The lower-bound proof checks all 64 compatible matchings of row and column inputs. At fanout excess five, two matchings leave 24 configurations. Each is ruled out by a finite cut certificate. This applies the fanout argument from upstream unit 124520 to the current table. [Checked bounds](CurrentBounds17.lean). [Fanout certificate](FanoutLower17.lean). [18-gate witness](Bounds.lean). [Upstream fanout proof](https://github.com/open-goat/pequalnp-proofs/blob/16a6362b1761cac0e81c355d0912752c3f57e147/lean/PEqualNP/Outside/V_meta_124520__k18.lean).

For a finite family of different tables, the selected factor may occupy any coordinate. With `t` ordinary or complemented copies of this six-by-six table and at least one ordinary copy, the product needs at least `2 * 6^t + 5` gates. One ordinary copy paired with either sign needs at least 77 gates. The encoding has one input wire per complete row tuple and one per complete column tuple. [Transfer theorem](../../lean/PEqualNP/Library/MonotoneFactorTransfer.lean). [Product proofs](SignedProductBounds17.lean).

For other six-by-six one-hot tables, the restriction checker takes the 36-bit truth table as an explicit argument. Supply proved lower bounds on selected entry masks. The checker tests the remaining circuit budget and a common theorem translates its certificate to the project’s circuit model. The example replays the 16-gate lower bound for this table using 123 restriction certificates. [General checker](../../lean/PEqualNP/Library/SixBySixCircuitSearch.lean). [Example](RestrictionReplay.lean).

The restriction certificate also applies to every six-by-six Boolean table with the same entries inside its mask. The circuit may behave arbitrarily elsewhere. For mask `0xaebaeb`, fixing 16 entries leaves 1,048,576 distinct completions, each requiring at least 11 gates. For mask `0x2fbefbef`, all 2,048 completions need at least 14 gates. For mask `0x3fffffff`, the last row is free and every one of its 64 completions needs at least 15 gates. The family sizes and gate bounds are proved together. [Transfer and counting](../../lean/PEqualNP/Library/SixBySixPatterns.lean). [Five checked families](CompletionFamilies.lean).

## Replay

The new certificates were checked with the pinned toolchain against upstream commit `16a6362b1761cac0e81c355d0912752c3f57e147`. From `lean/`, run the following commands in one shell.

```sh
lake build PEqualNP.Library.SixBySixPatterns PEqualNP.Library.Matrix4344976887Products PEqualNP.Library.MonotoneFactorTransfer PEqualNP.Outside.V_meta_124744__k14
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
```
