import GeometricCircuitCertificate
import OAI.LinearAlgebra.SpectralBooks.BinaryJointConvexity
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw

/-! The finite-span argument is adapted from the HilbertDiagonal contribution
at isavita/math commit c1cb0a53264999e4ea9d5c43c43fa097a75f4a2b. The
squared-distance identity and CAT(0) chart are from BookFlat and GridCubeExtension
in openai/math commit 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
noncomputable section
open scoped Classical RealInnerProductSpace
open Set OAI.HyperbolicObstruction

private theorem lineMap_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a v w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • v - w = (1 - t) • (a - w) + t • (v - w) by module,
    show a - v = (a - w) - (v - w) by abel, norm_add_sq_real, norm_sub_sq_real (a - w),
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
  ring

private theorem euclideanCATZero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : CATZero E := by
  intro a b
  refine ⟨AffineMap.lineMap a b, ⟨by simp, by simp, fun s _ t _ ↦ ?_⟩, fun z t ht ↦ ?_⟩
  · rw [dist_lineMap_lineMap, Real.dist_eq]
  · rw [dist_comm z, lineMap_sq a b z ht, dist_comm a z, dist_comm b z]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The normalized mean width of a finite support, evaluated in orthonormal coordinates
on its linear span. -/
def normalizedSpanWidth (S : Finset H) (hS : S.Nonempty) : ℝ :=
  let V := Submodule.span ℝ (S : Set H)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let coordinates (x : S) := (stdOrthonormalBasis ℝ V).repr
    (⟨x.val, Submodule.subset_span x.property⟩ : V)
  meanWidth (S.attach.image coordinates) (hS.attach.image coordinates)

/-- The shared-bit law of Theorem 5.3 on a Hilbert flat. This includes singleton supports
and finite supports in infinite-dimensional Hilbert spaces. -/
theorem diagonal_eq_normalizedSpanWidth
    {F X : Type*} [Field F] [MetricSpace X] (P : SpectralPlacementPrices F X)
    (e : H → X) (he : Isometry e) (S : Finset H) (hS : S.Nonempty) :
    P.diagonal (S.image e) = normalizedSpanWidth S hS := by
  classical
  let V := Submodule.span ℝ (S : Set H)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let b := (stdOrthonormalBasis ℝ V).repr
  let coordinates (x : S) : E := b (⟨x.val, Submodule.subset_span x.property⟩ : V)
  let sites := S.attach.image coordinates
  have hsites : sites.Nonempty := hS.attach.image coordinates
  let chart (y : E) := e ((b.symm y : V) : H)
  have hchart : Isometry chart := fun x y ↦
    (he (b.symm x : V) (b.symm y : V)).trans (b.symm.isometry x y)
  have himage : sites.image chart = S.image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨a.val, a.property, by simp [chart, coordinates]⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      let z : S := ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨coordinates z,
        Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, rfl⟩,
        by simp [chart, coordinates, z]⟩
  let Q := P.pullback chart hchart
  let hE := euclideanCATZero E
  have hjoint : Q.JointlyConvexDiagonal hE :=
    Q.jointlyConvexDiagonal_of_raw hE (SiteTensor.rawDiagonalJointConvexity F)
  change P.diagonal (S.image e) = meanWidth sites hsites
  rw [← himage, ← P.diagonal_pullback chart hchart]
  simpa using Q.flatDiagonalLaw_isometry hE hjoint isometry_id sites hsites


/-- On any nonempty finite collection of distinct sites in an inner-product flat,
a shared q-symbol has price log base two of q times the normalized mean width.
Singleton sets and the one-symbol alphabet are included. -/
theorem shared_alphabet_price_on_flat {K X : Type*} [Field K] [MetricSpace X]
    {I : Type} [Fintype I] [Nonempty I] (P : SpectralPlacementPrices K X)
    (e : H → X) (he : Isometry e) (p : I ↪ H) (q : Nat) (positive : 0 < q) :
    P.price (SiteTensor.Raw.diagonal I K (Fin q)) (e ∘ p) =
      normalizedSpanWidth (Finset.univ.image (p : I → H)) (Finset.univ_nonempty.image p) *
        Real.logb 2 q := by
  let placed : I ↪ X := ⟨e ∘ p, he.injective.comp p.injective⟩
  have image : Finset.univ.image (placed : I → X) = (Finset.univ.image (p : I → H)).image e := by
    simp [placed, Finset.image_image, Function.comp_def]
  rw [←diagonal_eq_normalizedSpanWidth P e he _ (Finset.univ_nonempty.image p), ←image]
  cases subsingleton_or_nontrivial I with
  | inl hs =>
    let i : I := Classical.choice inferInstance
    have point : (placed : I → X) = fun _ => placed i :=
      funext (fun j => congrArg placed (Subsingleton.elim j i))
    change P.price _ (placed : I → X) = _
    rw [point, P.collapsed, Finset.image_const Finset.univ_nonempty, P.diagonal_singleton, zero_mul]
  | inr ht =>
    exact diagonal_price_exact P placed _ positive (SiteTensor.ofRaw_eq_iff.mp rfl)

#print axioms shared_alphabet_price_on_flat
#print axioms diagonal_eq_normalizedSpanWidth
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates

namespace PEqualNP.GeometricCircuitCertificate
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound MonotoneTensorSlices

/-- For sites on a real inner-product flat, a shared alphabet certified by local
maps gives a mean-width lower bound for the tensor price and an OR-gate lower
bound for every monotone circuit accepting the tensor support and rejecting an anchor. -/
theorem meanWidth_price_and_or {K G H : Type*} [Field K] [MetricSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {I : Type} [Fintype I] [Nontrivial I]
    (P : SpectralPlacementPrices K G) (e : H → G) (he : Isometry e) (p : I ↪ H)
    (T : Raw.{0} I K) [∀ i, DecidableEq (T.Leg i)] (q : Nat) (positive : 0 < q)
    (restriction : (Raw.diagonal I K (Fin q)).Restricts T)
    {w : Nat} (wire : Fin w → Sigma T.Leg) (A : ((i : I) → T.Leg i) → Bool)
    (support : ∀ x, T.coeff x ≠ 0 → A x = true) (anchor : (i : I) → T.Leg i)
    (rejected : A anchor = false) (C : Circuit) (mono : Monotone2 C)
    (rep : ∀ x, C.eval (siteInput wire x) = A x) :
    normalizedSpanWidth (Finset.univ.image (p : I → H)) (Finset.univ_nonempty.image p) *
      Real.logb 2 q ≤ P.price T (e ∘ p) ∧ q ≤ gateCount true C + 1 := by
  let placed : I ↪ G := ⟨e ∘ p, he.injective.comp p.injective⟩
  obtain ⟨price, gates⟩ := price_and_or_of_diagonal P placed T q positive restriction
    wire A support anchor rejected C mono rep
  have image : Finset.univ.image (placed : I → G) = (Finset.univ.image (p : I → H)).image e := by
    simp [placed, Finset.image_image, Function.comp_def]
  rw [image, diagonal_eq_normalizedSpanWidth P e he _ (Finset.univ_nonempty.image p)] at price
  exact ⟨price, gates⟩

#print axioms meanWidth_price_and_or
end PEqualNP.GeometricCircuitCertificate
