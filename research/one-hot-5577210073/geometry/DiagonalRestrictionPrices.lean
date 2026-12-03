import OAI.LinearAlgebra.SpectralBooks.SpectralDiagonal

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open SiteTensor
noncomputable section
open scoped Classical NNReal

variable {K X : Type*} [Field K] [PseudoMetricSpace X]
variable {I : Type} [Fintype I] [Nontrivial I]

/-- A local restriction to a shared q-symbol certifies a lower price at the
chosen sites. The coefficient is the price of one shared bit on those sites. -/
theorem diagonal_price_lower (P : SpectralPlacementPrices K X) (p : I ↪ X)
    (T : Raw.{0} I K) {q : Nat} (hq : 0 < q)
    (restriction : (Raw.diagonal I K (Fin q)).Restricts T) :
    P.diagonal (Finset.univ.image (p : I → X)) * Real.logb 2 q ≤ P.price T p := by
  obtain ⟨φ,formula⟩ := P.normalized p
  let f := normalizedSpectrum.toRingHom φ
  have bound := φ.property.2.2.2.2 (ofRaw (Raw.diagonal I K (Fin q))) (ofRaw T) restriction
  rw [ofRaw_diagonal_fin_eq_natCast] at bound
  change f (q : TensorClass.{0} I K) ≤ f (ofRaw T) at bound
  rw [map_natCast] at bound
  have realBound : (q : ℝ) ≤ (f (ofRaw T) : ℝ) := by exact_mod_cast bound
  have nz : T.coeff ≠ 0 := by
    intro zero
    rw [(ofRaw_eq_zero_iff T).mpr zero,map_zero] at bound
    have : (0 : ℝ≥0) < q := by exact_mod_cast hq
    exact (not_le_of_gt this) bound
  let site : I := Classical.choice inferInstance
  have positive : 0 ≤ P.price (Raw.diagonal I K (Fin 2)) p :=
    dist_nonneg.trans (P.dist_le_diagonal p site site)
  rw [←P.price_binaryDiagonal_eq (p : I → X),formula T nz]
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hq) realBound) positive

/-- Mutual local restriction gives the exact price of the shared alphabet,
including for sizes that are not powers of two. -/
theorem diagonal_price_exact (P : SpectralPlacementPrices K X) (p : I ↪ X)
    (T : Raw.{0} I K) {q : Nat} (hq : 0 < q)
    (equivalent : T.Equivalent (Raw.diagonal I K (Fin q))) :
    P.price T p = P.diagonal (Finset.univ.image (p : I → X)) * Real.logb 2 q := by
  obtain ⟨φ,formula⟩ := P.normalized p
  let f := normalizedSpectrum.toRingHom φ
  have eq : ofRaw T = (q : TensorClass.{0} I K) :=
    (ofRaw_eq_iff.mpr equivalent).trans (ofRaw_diagonal_fin_eq_natCast I K q)
  have value : f (ofRaw T) = (q : ℝ≥0) := by rw [eq,map_natCast]
  have nz : T.coeff ≠ 0 := by
    intro zero
    rw [(ofRaw_eq_zero_iff T).mpr zero,map_zero] at value
    exact (by exact_mod_cast (Nat.ne_of_gt hq) : (q : ℝ≥0) ≠ 0) value.symm
  rw [←P.price_binaryDiagonal_eq (p : I → X),formula T nz]
  change _ * Real.logb 2 (f (ofRaw T) : ℝ) = _
  rw [value]
  norm_cast

/-- A matching tensor obtained by a permutation of the bases at each site. -/
def matchingTensor {I : Type} [Fintype I] (K : Type*) [Field K]
    {q : Nat} (e : I → Equiv.Perm (Fin q)) : Raw.{0} I K :=
  ⟨fun _ => Fin q,fun _ => inferInstance,fun x =>
    (Raw.diagonal I K (Fin q)).coeff (fun i => (e i).symm (x i))⟩

theorem matching_equivalent {I : Type} [Fintype I] {q : Nat} (e : I → Equiv.Perm (Fin q)) :
    (matchingTensor K e).Equivalent (Raw.diagonal I K (Fin q)) :=
  Raw.reindex_equivalent (fun i => (e i).symm) (fun _ => rfl)

theorem matching_support {I : Type} [Fintype I] {q : Nat} (e : I → Equiv.Perm (Fin q))
    (x : I → Fin q) (nz : (matchingTensor K e).coeff x ≠ 0) :
    ∃ j : Fin q, ∀ i, x i = e i j := by
  by_contra absent
  apply nz
  unfold matchingTensor Raw.diagonal
  dsimp only
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  intro equal
  exact absent ⟨j,fun i => (e i).symm_apply_eq.mp (congrFun equal i)⟩

#print axioms diagonal_price_lower
#print axioms diagonal_price_exact
#print axioms matching_equivalent
#print axioms matching_support
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
