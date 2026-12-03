# Circuit bounds for the five-by-five table 16065733

A promised input selects one row and one column among ten free input wires. Each gate has at most two inputs. Lean proves a lower bound of 12 gates with unrestricted NOT gates and verifies a 13-gate circuit on all 25 cells. A circuit with 12 gates would settle the remaining case. [Bounds](Bounds12.lean) · [Gate list](Construction.lean) · [Desk statement](https://pequalnp.com/desk/step?gap=L-meta-123881)

## Remaining work on the exact minimum

The normalized 12-gate search has 36 possible sets of live inputs. Restricting to the upper-left four-by-four table rules out 20 of them. Bits 0 through 4 denote row inputs and bits 5 through 9 denote column inputs. The file below lists the other 16 masks and proves that excluding them establishes the exact posted statement at 13. [Remaining masks and implication](RemainingStarts.lean) · [Checked enumeration](RootConfig12.lean)

## Tensor powers

For a positive number of copies, one input wire represents each whole row tuple, and another represents each whole column tuple. The general theorem counts distinct nonempty row and column profiles across different factors and also counts any zero profile in the product. For this table the bound is `5^t + 4^t ≤ C.size + 2` for every positive `t`. At two copies it gives 39 gates on 50 input wires. [General proof](../../lean/PEqualNP/Library/OneHotTensorProfiles.lean) · [Five-by-five proof](../../lean/PEqualNP/Methods/FiveByFiveTensorPowers.lean)

The transfer from one table to its tensor powers takes inspiration from the use of products and restrictions in the OpenAI manuscript. The Lean files derive the circuit bounds directly for the one-hot model. [Manuscript](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026)

## Replay

From a checkout with the repository's pinned Lean toolchain and dependencies, run `./research/five-by-five-16065733/replay.sh /path/to/pequalnp-proofs`. To replay the general profile theorem and the tensor-power example alone, append `PEqualNP.Methods.FiveByFiveTensorPowers`. The script builds the selected proofs and their dependencies in a temporary directory and replays them with `leanchecker`.

The base circuit search adapts the public 6-by-6 verifier in V_meta_124683__k14 and the previous one-NOT restriction work. The input-wire count uses the project's RepReads lemma. [Original search verifier](https://github.com/open-goat/pequalnp-proofs/blob/ddf3f0ccc6d9c7dd288e7ae7de9ad902946eccec/lean/PEqualNP/Outside/V_meta_124683__k14.lean) · [Earlier restriction proofs](https://github.com/isavita/pequalnp-proofs/tree/c662eb25d140b7efc948494ddf7fe0d52913d4ce/research/one-not-1876247781) · [RepReads](https://github.com/open-goat/pequalnp-proofs/blob/ddf3f0ccc6d9c7dd288e7ae7de9ad902946eccec/lean/PEqualNP/MetaComplexity/Helpers/RepReads.lean)
