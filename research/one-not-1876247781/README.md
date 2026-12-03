# The six-by-six one-NOT circuit for table 1876247781

This directory contains partial Lean proofs for [desk unit L-meta-124687](https://pequalnp.com/desk/step?gap=L-meta-124687). Each of the 36 promised inputs activates one row and one column among twelve input wires. Gates are AND, OR, and NOT with fan-in at most two. A circuit may use at most one NOT.

Lean proves a lower bound of 14 gates and checks a 15-gate circuit on all 36 inputs. The outstanding question is whether a 14-gate circuit can meet the NOT budget. [Bounds](Bounds.lean) · [Explicit circuit](Upper15.lean)

## Remaining cases

The normalized search starts with 49 possible sets of live inputs. Each mask uses bits 0 through 5 for rows and 6 through 11 for columns. The proof excludes 34 of these starting sets at a budget of 14 gates. The 15 remaining masks are listed below. [Enumeration](RootLedger.lean) · [Excluded masks and theorem](CircuitSupportLedger.lean)

```text
2015, 2047, 3551, 3575, 3583, 3839, 3959, 3967, 4063, 4079, 4087, 4091, 4093, 4094, 4095
```

Across these 15 starting sets, the enumeration gives 3,566 first moves. The kernel excludes 1,943 of them. A proof excluding the 1,623 listed continuations would establish the exact 15-gate desk statement. Indices start at zero, with binary gates first. [Counts and reduction to the desk statement](RemainingMoves.lean) · [First-gate theorem](GridFrontier.lean)

The restriction certificates project a possible continuation onto selected cells, accounting for live signals that become constant. A contributor can transport an existing lower bound by a permutation of the observed cells. The runtime enumerators have proofs of equality with the definitions used by the kernel. [Restriction rule](GridSearch.lean) · [Relabeling theorem](GridTransfer.lean) · [Finite enumeration](GridRuntime.lean)

A lower bound also transfers when several destination observations read the same source cell, or input wires become equal or constant. This preserves both the number of gates and the NOT budget. On starting mask 4093, the proof rules out first move 126 by sampling 20 observations from 19 distinct cells. [General theorem for Boolean circuit tables](GridSampling.lean) · [Checked repeated-cell example](SampledCofactors.lean)

## Replaying the proofs

From this proof branch, set `project` to the path of an upstream project checkout at commit `800855f30d685d5817817c98a7232cf8b66b7dd6` with its pinned Lean and Mathlib versions. Build the imported project definitions in that checkout.

```sh
(cd "$project/lean" && lake exe cache get && lake build PEqualNP.Defs PEqualNP.Defs.MetaComplexityLgpMono PEqualNP.Defs.NestedCoverCircuit PEqualNP.Defs.Represents PEqualNP.Defs.NotBracket)
sh research/one-not-1876247781/replay.sh "$project"
```

The script compiles the declared dependencies in a temporary directory and runs `leanchecker` on the requested results. To replay just the construction, use `sh research/one-not-1876247781/replay.sh "$project" Upper15`. The bounds and the excluded-support theorem depend on `propext`, `Classical.choice`, and `Quot.sound`. [Replay script](replay.sh) · [Build order](modules.txt)

The proof of the unrestricted lower bound adapts work by Demi Plessas, Junko Tambo, and Uwe Schwarz under Apache-2.0. [Source attribution](Lower14.lean)
