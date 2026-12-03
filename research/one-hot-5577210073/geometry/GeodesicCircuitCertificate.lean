import GeometricCircuitCertificate
import GeodesicMeanWidth

namespace PEqualNP.GeometricCircuitCertificate
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound MonotoneTensorSlices

/-- Any collection of distinct sites on an isometric line gives a circuit
certificate whose geometric coefficient is its normalized Gaussian mean width. -/
theorem line_meanWidth_price_and_or {K X : Type*} [Field K] [PseudoMetricSpace X]
    {I : Type} [Fintype I] [Nontrivial I] (P : SpectralPlacementPrices K X)
    (e : ℝ → X) (he : Isometry e) (p : I ↪ ℝ) (T : Raw.{0} I K)
    [∀ i, DecidableEq (T.Leg i)] (q : Nat) (positive : 0 < q)
    (restriction : (Raw.diagonal I K (Fin q)).Restricts T)
    {w : Nat} (wire : Fin w → Sigma T.Leg) (A : ((i : I) → T.Leg i) → Bool)
    (support : ∀ x, T.coeff x ≠ 0 → A x = true) (anchor : (i : I) → T.Leg i)
    (rejected : A anchor = false) (C : Circuit) (mono : Monotone2 C)
    (rep : ∀ x, C.eval (siteInput wire x) = A x) :
    meanWidth (Finset.univ.image (p : I → ℝ)) (Finset.univ_nonempty.image p) *
      Real.logb 2 q ≤ P.price T (e ∘ p) ∧ q ≤ gateCount true C + 1 := by
  let placed : I ↪ X := ⟨e ∘ p, he.injective.comp p.injective⟩
  obtain ⟨price, gates⟩ := price_and_or_of_diagonal P placed T q positive restriction
    wire A support anchor rejected C mono rep
  have image : Finset.univ.image (placed : I → X) = (Finset.univ.image (p : I → ℝ)).image e := by
    simp [placed, Finset.image_image, Function.comp_def]
  rw [image, diagonal_line_meanWidth P e he _ (Finset.univ_nonempty.image p)] at price
  exact ⟨price, gates⟩

#print axioms line_meanWidth_price_and_or
end PEqualNP.GeometricCircuitCertificate
