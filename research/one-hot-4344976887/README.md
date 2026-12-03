# One-hot products and table 4344976887

[MonotoneProductInputs](../../lean/PEqualNP/Library/MonotoneProductInputs.lean) counts the row and column wires that a monotone circuit must read for a finite product of Boolean matrices. In the one-hot model, each complete row tuple has a wire and each complete column tuple has a wire.

[The six-by-six example](../../lean/PEqualNP/Library/Matrix4344976887Products.lean) has rectangle-cover number 5. Its complement has cover number 6. The proof gives both the rectangles and a matching fooling set for each table. One factor of each needs 30 rectangles. Any two factors need at least 71 monotone gates with one input wire per tuple.

[The single-copy circuit](Bounds.lean) has 18 gates. Every monotone fan-in-two circuit representing the same table on one active row and one active column needs at least 14 gates. The lower bound specializes the project's [accepted proof for circuits with at most one NOT](../../lean/PEqualNP/Outside/V_meta_124744__k14.lean).

The sources were checked against upstream commit `3b873a75988f9660f3e354dd7c7a23b805839770`. This research branch carries the accepted source file unchanged so its theorem is available alongside the new proofs. From `lean/`, run `lake build PEqualNP.Library.Matrix4344976887Products PEqualNP.Outside.V_meta_124744__k14` and `lake env lean ../research/one-hot-4344976887/Bounds.lean`.
