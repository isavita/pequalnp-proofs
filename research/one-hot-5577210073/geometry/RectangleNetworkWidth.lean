import RectangleCoverPrices
import BooleanNetworkPrices

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open SiteTensor
noncomputable section

variable {I : Type} [Fintype I] [Nontrivial I] {J K : Type*} [Field K]

/-- An arbitrary coefficient encoding of a covered Boolean edge family has
network price at most the sum of the rectangle budgets times the edge lengths. -/
theorem rectangle_network_price_le {X : Type*} [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : I ↪ X) (labels : List J)
    (edge : J → BooleanEdge I) (code : J → Bool → K) (k : J → Nat)
    (covers : ∀ j ∈ labels, HasRectangleCover (edge j).table (k j))
    (positive : ∀ j ∈ labels, 0 < ((edge j).encode (code j)).coefficients.rank) :
    P.price (matrixNetwork (labels.map fun j => (edge j).encode (code j))) p ≤
      (labels.map fun j => dist (p ((edge j).endpoints 0)) (p ((edge j).endpoints 1)) * k j).sum := by
  rw [matrix_network_price P p _ (by
    rintro _ h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact positive j hj),List.map_map]
  induction labels with
  | nil => simp
  | cons j rest ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply]
    apply add_le_add _ (ih (fun i hi => covers i (List.mem_cons_of_mem _ hi))
      (fun i hi => positive i (List.mem_cons_of_mem _ hi)))
    apply mul_le_mul_of_nonneg_left _ dist_nonneg
    have bound := scalar_rank_le_rectangle_cover (covers j (by simp)) (code j)
    have log := Real.logb_le_logb_of_le (b := (2:ℝ)) (by norm_num)
      (by exact_mod_cast positive j (List.mem_cons_self ..))
      (show (((edge j).encode (code j)).coefficients.rank : ℝ) ≤ 2^(k j) by exact_mod_cast bound)
    simpa [Real.logb_pow, Real.logb_self_eq_one] using log

/-- The edge table is the zero indicator for noncontainment of two subsets. -/
def subsetIncidenceEdge (K : Type*) [Field K] (k : Nat) (ends : Fin 2 ↪ I) : MatrixEdge I K :=
  ⟨2^k,indicatorMatrix K (noncontainmentTable k) false,ends⟩

omit [Fintype I] [Nontrivial I] in
private theorem edgeRank (k : Nat) (ends : Fin 2 ↪ I) :
    (subsetIncidenceEdge K k ends).coefficients.rank = 2^k := noncontainment_zero_rank k K

omit [Fintype I] [Nontrivial I] in
private theorem edgeLogRank (k : Nat) (ends : Fin 2 ↪ I) :
    Real.logb 2 (subsetIncidenceEdge K k ends).coefficients.rank = (k:ℝ) := by
  rw [edgeRank]
  simp [Real.logb_pow,Real.logb_self_eq_one]

omit [Fintype I] [Nontrivial I] in
private theorem edgeEndpoints (k : Nat) (ends : Fin 2 ↪ I) :
    (subsetIncidenceEdge K k ends).endpoints = ends := rfl

/-- Any finite independent network of integer budgets attains the rectangle
price bound over every field at every placement, using the same edge tables. -/
theorem subset_incidence_network_price {X : Type*} [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : I ↪ X) (labels : List J)
    (ends : J → Fin 2 ↪ I) (k : J → Nat) :
    P.price (matrixNetwork (labels.map fun j => subsetIncidenceEdge K (k j) (ends j))) p =
      (labels.map fun j => dist (p (ends j 0)) (p (ends j 1)) * k j).sum := by
  rw [matrix_network_price P p _ (by
    rintro _ h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rw [edgeRank]
    exact Nat.two_pow_pos _),List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  change dist _ _ * Real.logb 2 (subsetIncidenceEdge K (k j) (ends j)).coefficients.rank = _
  rw [edgeLogRank]
  rfl

/-- On any Euclidean flat, the same Boolean edge tables realize the normalized
Gaussian mean width of all subset sums of the integer-weighted edge vectors. -/
theorem subset_incidence_network_mean_width {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MetricSpace X]
    (P : SpectralPlacementPrices K X) (embed : E → X) (isometry : Isometry embed)
    (p : I ↪ E) (labels : List J) (ends : J → Fin 2 ↪ I) (k : J → Nat) :
    let vectors := labels.map fun j => (k j : ℝ) • (p (ends j 0) - p (ends j 1))
    P.price (matrixNetwork (labels.map fun j => subsetIncidenceEdge K (k j) (ends j))) (embed ∘ p) =
      meanWidth (subsetSums vectors) (subsetSums_nonempty vectors) := by
  have h := matrix_network_mean_width P embed isometry p
    (labels.map fun j => subsetIncidenceEdge K (k j) (ends j)) (by
      rintro _ h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      rw [edgeRank]
      exact Nat.two_pow_pos _)
  simpa only [List.map_map,Function.comp_def,edgeLogRank,edgeEndpoints] using h

#print axioms rectangle_network_price_le
#print axioms subset_incidence_network_price
#print axioms subset_incidence_network_mean_width
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
