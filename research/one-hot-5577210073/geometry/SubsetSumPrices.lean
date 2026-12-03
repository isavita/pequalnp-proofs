import EuclideanMeanWidthCircuit
import OAI.LinearAlgebra.SpectralBooks.MinkowskiSupport

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open scoped Classical Pointwise
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Computing the Gaussian width in the linear span gives the ordinary width
of the same sites in any finite-dimensional ambient inner-product space. -/
theorem normalizedSpanWidth_eq_meanWidth (S : Finset E) (hS : S.Nonempty) :
    normalizedSpanWidth S hS = meanWidth S hS := by
  let V := Submodule.span ℝ (S : Set E)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let b := (stdOrthonormalBasis ℝ V).repr
  let coordinates (x : S) := b (⟨x.val, Submodule.subset_span x.property⟩ : V)
  let sites := S.attach.image coordinates
  let embed := V.subtypeₗᵢ.comp b.symm.toLinearIsometry
  have restore : sites.image embed = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
      simp [embed,coordinates]
    · intro hx
      let z : S := ⟨x,hx⟩
      exact Finset.mem_image.mpr ⟨coordinates z,Finset.mem_image.mpr ⟨z,Finset.mem_attach _ _,rfl⟩,
        by simp [embed,coordinates,z]⟩
  have eq := meanWidth_linearIsometry embed sites (hS.attach.image coordinates)
  change meanWidth sites (hS.attach.image coordinates) = meanWidth S hS
  simpa only [restore] using eq.symm

/-- All subset sums of a list of generating vectors. Each vector is included or omitted independently. -/
def subsetSums {H : Type*} [AddCommGroup H] : List H → Finset H
  | [] => {0}
  | v :: rest => ({0,v} : Finset H) + subsetSums rest

theorem subsetSums_nonempty {H : Type*} [AddCommGroup H] (vs : List H) : (subsetSums vs).Nonempty := by
  induction vs with
  | nil => exact Finset.singleton_nonempty _
  | cons v rest ih => exact (Finset.insert_nonempty _ _).add ih

/-- The normalized mean width of the subset sums is the sum of the generator
lengths. The generators may repeat, vanish, or be linearly dependent. -/
theorem meanWidth_subsetSums (vs : List E) :
    meanWidth (subsetSums vs) (subsetSums_nonempty vs) = (vs.map fun v => ‖v‖).sum := by
  induction vs with
  | nil =>
    simpa [subsetSums] using meanWidth_pair (0 : E) 0
  | cons v rest ih =>
    change meanWidth (({0,v} : Finset E) + subsetSums rest) _ = _
    rw [meanWidth_add _ _ (Finset.insert_nonempty _ _) (subsetSums_nonempty rest), meanWidth_pair, ih]
    simp

/-- A shared alphabet at the distinct subset sums of generating vectors has
exact spectral price equal to log base two of its size times the total length. -/
theorem shared_price_subsetSums {K X : Type*} [Field K] [MetricSpace X]
    {I : Type} [Fintype I] [Nonempty I] (P : SpectralPlacementPrices K X)
    (e : E → X) (he : Isometry e) (p : I ↪ E) (vs : List E)
    (sites : Finset.univ.image (p : I → E) = subsetSums vs) (q : Nat) (pos : 0 < q) :
    P.price (SiteTensor.Raw.diagonal I K (Fin q)) (e ∘ p) = (vs.map fun v => ‖v‖).sum * Real.logb 2 q := by
  rw [shared_alphabet_price_on_flat P e he p q pos, normalizedSpanWidth_eq_meanWidth]
  have width : meanWidth (Finset.univ.image (p : I → E)) (Finset.univ_nonempty.image p) =
      (vs.map fun v => ‖v‖).sum := by
    simpa only [sites] using meanWidth_subsetSums vs
  rw [width]

/-- For unit-length generating segments the price is the number of segments
times log base two of the shared alphabet size. -/
theorem unit_segments_shared_price {K X : Type*} [Field K] [MetricSpace X]
    {I : Type} [Fintype I] [Nonempty I] (P : SpectralPlacementPrices K X)
    (e : E → X) (he : Isometry e) (p : I ↪ E) (vs : List E)
    (unit : ∀ v ∈ vs, ‖v‖ = 1) (sites : Finset.univ.image (p : I → E) = subsetSums vs)
    (q : Nat) (pos : 0 < q) :
    P.price (SiteTensor.Raw.diagonal I K (Fin q)) (e ∘ p) = vs.length * Real.logb 2 q := by
  rw [shared_price_subsetSums P e he p vs sites q pos]
  have sum (ws : List E) (ones : ∀ w ∈ ws, ‖w‖ = 1) :
      (ws.map fun w => ‖w‖).sum = (ws.length : ℝ) := by
    induction ws with
    | nil => simp
    | cons v rest ih =>
      simp [ones v (by simp), ih (fun w hw => ones w (List.mem_cons_of_mem v hw)), add_comm]
  rw [sum vs unit]

/-- The total segment length certifies the tensor price at these sites, and
the same shared alphabet certifies the OR count of a circuit accepting its support. -/
theorem subsetSums_price_and_or {K X : Type*} [Field K] [MetricSpace X]
    {I : Type} [Fintype I] [Nontrivial I] (P : SpectralPlacementPrices K X)
    (e : E → X) (he : Isometry e) (p : I ↪ E) (vs : List E)
    (sites : Finset.univ.image (p : I → E) = subsetSums vs)
    (T : SiteTensor.Raw.{0} I K) [∀ i, DecidableEq (T.Leg i)]
    (q : Nat) (pos : 0 < q) (restriction : (SiteTensor.Raw.diagonal I K (Fin q)).Restricts T)
    {w : Nat} (wire : Fin w → Sigma T.Leg) (A : ((i : I) → T.Leg i) → Bool)
    (support : ∀ x, T.coeff x ≠ 0 → A x = true) (anchor : (i : I) → T.Leg i)
    (rejected : A anchor = false) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (rep : ∀ x, C.eval (PEqualNP.MonotoneTensorSlices.siteInput wire x) = A x) :
    (vs.map fun v => ‖v‖).sum * Real.logb 2 q ≤ P.price T (e ∘ p) ∧
      q ≤ PEqualNP.MonotoneRectangleBound.gateCount true C + 1 := by
  obtain ⟨price,gates⟩ := PEqualNP.GeometricCircuitCertificate.meanWidth_price_and_or P e he p T q pos
    restriction wire A support anchor rejected C mono rep
  have width : normalizedSpanWidth (Finset.univ.image (p : I → E)) (Finset.univ_nonempty.image p) =
      (vs.map fun v => ‖v‖).sum := by
    rw [normalizedSpanWidth_eq_meanWidth]
    simpa only [sites] using meanWidth_subsetSums vs
  exact ⟨width ▸ price, gates⟩

#print axioms unit_segments_shared_price
#print axioms subsetSums_price_and_or
#print axioms normalizedSpanWidth_eq_meanWidth
#print axioms meanWidth_subsetSums
#print axioms shared_price_subsetSums
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
