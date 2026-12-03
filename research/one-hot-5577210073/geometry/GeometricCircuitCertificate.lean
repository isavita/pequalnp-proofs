import DiagonalRestrictionPrices
import PEqualNP.Library.MonotoneTensorDiagonal

namespace PEqualNP.GeometricCircuitCertificate
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound MonotoneTensorSlices MonotoneTensorDiagonal

/-- One tuple of local linear maps certifies both a spectral price for the tensor
and an OR-gate lower bound for a circuit accepting its support. -/
theorem price_and_or_of_diagonal {K G : Type*} [Field K] [PseudoMetricSpace G]
    {I : Type} [Fintype I] [Nontrivial I] (P : SpectralPlacementPrices K G)
    (p : I ↪ G) (T : Raw.{0} I K) [∀ i, DecidableEq (T.Leg i)]
    (q : Nat) (positive : 0 < q) (restriction : (Raw.diagonal I K (Fin q)).Restricts T)
    {w : Nat} (wire : Fin w → Sigma T.Leg) (A : ((i : I) → T.Leg i) → Bool)
    (support : ∀ x, T.coeff x ≠ 0 → A x = true) (anchor : (i : I) → T.Leg i)
    (rejected : A anchor = false) (C : Circuit) (mono : Monotone2 C)
    (rep : ∀ x, C.eval (siteInput wire x) = A x) :
    P.diagonal (Finset.univ.image (p : I → G)) * Real.logb 2 q ≤ P.price T p ∧
      q ≤ gateCount true C + 1 := by
  refine ⟨diagonal_price_lower P p T positive restriction,?_⟩
  obtain ⟨L,hL⟩ := restriction
  obtain ⟨i,j,distinct⟩ := exists_pair_ne I
  apply diagonal_restriction_or_bound wire A T.coeff support anchor rejected C mono rep i j distinct.symm
    (fun _ : Fin q => (1 : K)) (fun _ => one_ne_zero) L
  funext y
  calc
    localMap L T.coeff y = ∑ x, T.coeff x * ∏ i, L i (y i) (x i) := by
      unfold localMap
      apply Finset.sum_congr rfl
      intro x _
      exact mul_comm _ _
    _ = (Raw.diagonal I K (Fin q)).coeff y := (hL y).symm
    _ = diagonal (fun _ : Fin q => (1 : K)) y := by
      classical
      simp only [Raw.diagonal,diagonal]
      apply Finset.sum_congr rfl
      intro a _
      by_cases same : y = (fun _ => a) <;> simp [same]

#print axioms price_and_or_of_diagonal
end PEqualNP.GeometricCircuitCertificate
