# Field characteristic and desk table 5577210073

For a square Boolean incidence matrix of size `n+1`, an integer minor of size `n` with determinant +1 or −1 gives rank at least `n` in every field. The integer determinant of the whole matrix decides between the two possible ranks. The rank is `n` when the determinant maps to zero in the field and `n+1` otherwise. The product theorem accepts different factor sizes, different minors and different determinants in the same family. [Lean criterion](../../lean/PEqualNP/Library/TensorUnitMinorRank.lean).

For desk table `5577210073`, the ordinary and complemented incidence matrices have integer determinants +2 and −2. Each has a five-by-five minor of determinant −1. With `t` independent copies of either sign, the incidence rank is `5^t` in characteristic two and `6^t` over every other field. With `a` ordinary and `b` complemented copies, the exact rectangle-cover number is `5^a 6^b`. The proof supplies both a cover and a fooling set in each factor. This applies the multiplicative flattening rank from §2.1 of the tensor paper. [Rank and cover proof](SignedTensor5577210073.lean). [Manuscript, page 7](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=7).

The exact minimum for the original table is 18 gates. The checked proof gives an 18-gate witness and excludes every smaller circuit. [Exact statement and replay](exact/README.md). Gates have fan-in at most two. Each input activates exactly one row wire and one column wire. The circuit uses three initial row-column unions. The fanout lower bound adapts the upstream finite cut checker credited in its source. [Checked interval](Bounds17To18.lean). [18-gate circuit](Upper18.lean). [Lower bound](FanoutLower17.lean).

For a list of observed signals, the library decides exactly which words can be expressed using those signals, constant false, AND and OR. For each positive entry it intersects the signals active there, then checks whether that intersection stays inside the target. The ordered-gate test works when the two operands of each designated AND gate may be enlarged by expressions in earlier gate outputs. Restricting to any selection of entries preserves a successful realization. [General Lean proofs](../../lean/PEqualNP/Library/MonotoneSignalClosure.lean).

Of 357 explicitly listed candidate families of designated gates, 180 can realize the target with that unrestricted allowance for intervening expressions. For the remaining 177, the proof gives a restriction to at most five of the 36 cells on which every gate order fails. The single-copy bounds above count all circuit gates. [Classification with replayable witnesses](ProducerRosterFull.lean).

For any one-hot table and any monotone fan-in-two circuit, the rejected cells have a rectangle cover of size at most two to the number of AND gates. The accepted cells satisfy the corresponding bound for OR gates. The construction chooses a parent once at each counted gate and allows the same gate to feed multiple later gates. For independent factors, the cover and fooling-set certificates multiply. These bounds apply to any enumeration of the product's rows and columns. [General Lean theorems](../../lean/PEqualNP/Library/MonotoneRectangleBound.lean).

For this table the complement needs six rectangles. Two AND gates would give at most four. An explicit circuit with three AND gates and sixteen OR gates attains the lower bound of three ANDs. The exact total gate minimum is 18. [Exact proof](exact/Exact5577210073.lean). [Three-AND witness and proof](GatePrices5577210073.lean).

A matching of size q among the accepted cells of a one-hot table with a rejected cell forces at least q − 1 OR gates. Fix any rejected input. A certificate for its value needs at most one more input coordinate than the OR count. Each accepted matching cell changes a different eligible coordinate. Independent matchings multiply, even for different tables and arbitrary product enumerations. This adapts the paper’s use of independent tensor factors and restrictions. [Input certificates and the product theorem](../../lean/PEqualNP/Library/MonotoneInputCertificate.lean).

The incidence rank itself gives an OR lower bound for every one-hot table. Over any field, a monotone fan-in-two circuit with k OR gates has incidence rank at most k + 1. A certificate at a rejected input covers every accepted cell by at most k + 1 whole rows and columns. Every matrix supported on these cells factors through the selected coordinates. For independent tables the flattening ranks multiply, so k + 1 must be at least the product of the ranks. Constant tables are included in the incidence-rank statement. [Rank and circuit proof](../../lean/PEqualNP/Library/MonotoneFlatteningRank.lean). [Manuscript, §2.1](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=7).

The same circuit certificate applies to any finite number of sites, with a separate alphabet for each site. Each wire tests one site for one symbol. If the circuit rejects a tuple, at most `k + 1` site-symbol pairs cover all accepted tuples, where `k` counts its OR gates. Every tensor supported on the accepted tuples is a sum of at most `k + 1` slices. Each slice factors into a function of one site and a function of all other sites. The same bound holds after independent linear maps at the sites, including changes of dimension. Accepted matchings also give a product lower bound when independent factors are grouped at corresponding sites. [Coordinate cover, product matchings, and slice proofs](../../lean/PEqualNP/Library/MonotoneTensorSlices.lean). [Tensor products and local restrictions in the manuscript, §2.1](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=7).

For this table an eight-cell certificate at the rejected cell (0,2) forces seven OR gates. Each of the two signed factors has a perfect accepted matching. Every nonempty product of t signed copies therefore needs at least 6^t − 1 OR gates, including 35 for two copies. [Checked witnesses and bounds](OrBounds5577210073.lean).

For candidate circuits, fixing several inputs to zero saves each OR gate directly reading one of those inputs. Cutting a circuit at all its AND gates leaves their operands and the final output jointly obtainable from the input and AND-output words within the original OR count. The library checks that budget with shared intermediate signals on any finite collection of samples. [Input restriction](../../lean/PEqualNP/Library/CircuitInputRestriction.lean). [Joint OR synthesis](../../lean/PEqualNP/Library/OrGateSynthesis.lean). [Circuit-to-search theorem](../../lean/PEqualNP/Library/CircuitOrBudget.lean).

The diagonal tensor in §2.1 of the paper gives an OR-gate certificate over every field. Suppose a monotone circuit uses single-site equality inputs, accepts the support of a coefficient tensor, and rejects at least one tuple. If independent local linear maps produce a diagonal with `q` nonzero entries on at least two sites, the circuit needs at least `q − 1` OR gates. The proof establishes the exact slice rank of a weighted diagonal over finite and infinite fields. Independently witnessed diagonal lengths multiply when corresponding sites are grouped. [Diagonal restriction and product proofs](../../lean/PEqualNP/Library/MonotoneTensorDiagonal.lean). [Manuscript, §2.1](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=7).

For this table and its complement, six accepted cells occupy different rows and columns. Giving those cells coefficient one produces a length-six diagonal after a local column permutation. A product of `t` independently chosen signs supports a tensor with a diagonal of length `6^t` in every characteristic. A circuit for a nonempty product therefore needs at least `6^t − 1` OR gates. The coefficient tensor here is supported on the chosen cells. The separate calculation of the full incidence matrix gives rank five per factor in characteristic two. [Signed diagonal witnesses](Diagonal5577210073.lean). [Full incidence ranks](SignedTensor5577210073.lean).

The same local maps certify the geometric price of the supported tensor in the preprint’s spectral space. The fleet example computes the exact price of matching tensors for every product of signs of this table. [Price proofs and replay instructions](geometry/README.md).

Two necessary tests on the same list of 357 candidate AND-gate families retain 120. The first test retains 180. The second checks how many shared binary OR gates are needed to construct their operand signatures. It leaves 89 four-gate families and 31 five-gate families. A normalized circuit with injective input wires, at most six excess uses, and an AND-gate family on the list must belong to the retained sublist. The single-copy minimum remains between 17 and 18. [Exact counts and implication for circuits](SignalPriceRoster.lean). [Counting shared gates](RawSignalCharge.lean). [OR synthesis witnesses and rejection certificates](../../lean/PEqualNP/Library/OrGateSynthesis.lean).

To replay the two tests and their 72 certificate modules with the pinned toolchain, run `bash research/one-hot-5577210073/replay-signal-prices.sh` from the repository root.

## Replay

From `lean/` in this branch, use the pinned toolchain.

```sh
lake build PEqualNP.Library.MonotoneTensorDiagonal PEqualNP.Library.MonotoneTensorSlices PEqualNP.Library.MonotoneFlatteningRank PEqualNP.Library.CircuitOrBudget PEqualNP.Library.MonotoneInputCertificate PEqualNP.Library.MonotoneRectangleBound PEqualNP.Library.MonotoneSignalClosure PEqualNP.Library.TensorUnitMinorRank PEqualNP.Defs
proof_dir="$(cd ../research/one-hot-5577210073 && pwd)"
export LEAN_PATH="$proof_dir:$(lake env printenv LEAN_PATH)"
cd "$proof_dir"
lean -j1 -o SignedTensor5577210073.olean SignedTensor5577210073.lean
leanchecker -v SignedTensor5577210073
lean -j1 -o Diagonal5577210073.olean Diagonal5577210073.lean
leanchecker -v Diagonal5577210073
lean -j1 -o GatePrices5577210073.olean GatePrices5577210073.lean
leanchecker -v GatePrices5577210073
lean -j1 -o OrBounds5577210073.olean OrBounds5577210073.lean
leanchecker -v OrBounds5577210073
lean -j1 -o ProducerRosterFull.olean ProducerRosterFull.lean
leanchecker -v ProducerRosterFull
lean -j1 -o FanoutLower17.olean FanoutLower17.lean
leanchecker -v FanoutLower17
lean -j1 -o Upper18.olean Upper18.lean
leanchecker -v Upper18
lean -j1 -o Bounds17To18.olean Bounds17To18.lean
leanchecker -v Bounds17To18
```
