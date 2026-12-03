# Shared alphabets, geometric prices, and circuit size

A restriction to a shared alphabet of size `q > 0` gives a lower bound for the spectral price of a tensor. Multiply the shared-bit price of the finite site set by `log₂ q`. Mutual restriction gives equality. The coefficient field is arbitrary, and the placements are injective. These statements use the preprint's definitions of spectral placement price and local restriction directly. [Price inequalities](DiagonalRestrictionPrices.lean).

For a monotone AND/OR circuit on single-site equality inputs, the same restriction also certifies at least `q − 1` OR gates. The circuit must accept every tuple with nonzero coefficient and reject at least one tuple. An application can supply any coefficient tensor with this support property. [Combined circuit and price theorem](GeometricCircuitCertificate.lean).

For the six-by-six desk table 5577210073, each choice of sign contains a perfect matching. A product of `t` independently chosen signs supports a matching tensor with spectral price exactly `dist(p₀,p₁) × t × log₂ 6`. This is the price of the exhibited tensor. [Signed products](SpectralPrice5577210073.lean). [Circuit lower bound for these products](../Diagonal5577210073.lean).

The paper identifies the shared-bit coefficient on Euclidean flats with normalized mean width in Theorem 5.3. Its tensor restriction order and normalized spectra supply the geometric half of the combined certificate. [Manuscript and LaTeX sources](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026).

## Replay

Use this research branch of `pequalnp-proofs` with its pinned Lean 4.36 mathlib dependencies available, and an `openai/math` checkout at `3344da59991ed94f9ba711217b29c1d760badfa6`. Run the following from the research checkout.

```sh
python3 research/one-hot-5577210073/geometry/replay-geometry.py . /path/to/openai-math
```

The script compiles the referenced source modules in a fresh directory and independently replays all three certificates with `leanchecker`. It checks the reported axioms for every displayed theorem. The included compatibility patch makes the real coercions explicit in one proof from the paper's Lean 4.34.1 sources. The script applies it to a temporary copy. [Compatibility patch](lean-4.36.patch).
