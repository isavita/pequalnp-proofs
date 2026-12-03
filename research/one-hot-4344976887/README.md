# One-hot products and table 4344976887

[MonotoneProductInputs](../../lean/PEqualNP/Library/MonotoneProductInputs.lean) counts the row and column wires that a monotone circuit must read for a finite product of Boolean matrices. Each complete row tuple has a wire, and each complete column tuple has a wire.

[MonotoneSubmatrix](../../lean/PEqualNP/Library/MonotoneSubmatrix.lean) transfers a gate lower bound through an arbitrary row and column embedding. Its product theorem takes a factor with both values in every row and column. If this factor has `p` input wires and needs at least `L` gates, multiplying by a table with a positive cell in every row and column gives `size + p ≥ L + N`, where `N` counts input wires in the product. The proof fixes the second factor at a positive cell, applies the project's gate-elimination theorem for induced tables, and renames the surviving inputs. Forward and missing reads retain their circuit semantics.

[The six-by-six example](../../lean/PEqualNP/Library/Matrix4344976887Products.lean) has rectangle-cover number 5. Its complement has cover number 6. The proof gives rectangles and a matching fooling set for each table. One factor of each needs 30 rectangles. Any two signed copies need at least 71 gates.

[The single-copy range](CurrentBounds.lean) is 16 to 18 monotone fan-in-two gates. The [18-gate circuit](Bounds.lean) is checked on all 36 promised inputs. The [16-gate certificate](MonotoneLower16.lean) adapts the finite search checker from [upstream unit 124111](https://github.com/open-goat/pequalnp-proofs/blob/3b873a75988f9660f3e354dd7c7a23b805839770/lean/PEqualNP/Outside/V_meta_124111__k15.lean) to this table. Its 123 restrictions are checked by kernel reduction.

[MatrixProductLift](MatrixProductLift.lean) applies that lower bound to any active second table. One ordinary copy followed by `t` ordinary or complemented copies needs at least `2 * 6^(t+1) + 4` gates. Two copies, including at least one ordinary factor, therefore need at least 76 gates with one input wire per row tuple and per column tuple.

[MonotoneFactorTransfer](../../lean/PEqualNP/Library/MonotoneFactorTransfer.lean) accepts a finite family of different tables and a chosen coordinate. Its lower bound applies to the entire product for any ordering of the tuple wires. [SignedProductBounds](SignedProductBounds.lean) specializes the formula to any finite index set of ordinary and complemented copies. An ordinary copy at any site gives `2 * 6^|I| + 4` gates.

## Replay

The sources were checked against upstream commit `3b873a75988f9660f3e354dd7c7a23b805839770` with the pinned Lean toolchain. From `lean/`, run the following commands in a shell. The product transfer and its concrete application can be checked independently of the earlier proof for circuits with one NOT.

```sh
lake build PEqualNP.Library.Matrix4344976887Products PEqualNP.Library.MonotoneFactorTransfer
lean_project="$PWD"
proof_dir="$(cd ../research/one-hot-4344976887 && pwd)"
export LEAN_PATH="$proof_dir:$(lake env printenv LEAN_PATH)"
cd "$proof_dir"
lean -j1 -s 131072 -o MonotoneLower16.olean MonotoneLower16.lean
leanchecker -v MonotoneLower16
lean -o MatrixProductLift.olean MatrixProductLift.lean
leanchecker -v MatrixProductLift
lean -o SignedProductBounds.olean SignedProductBounds.lean
leanchecker -v SignedProductBounds
```

To replay the combined single-copy statement, build its witness dependency and run the following commands in the same shell.

```sh
(cd "$lean_project" && lake build PEqualNP.Outside.V_meta_124744__k14)
lean -o Bounds.olean Bounds.lean
lean -o CurrentBounds.olean CurrentBounds.lean
leanchecker -v CurrentBounds
```
