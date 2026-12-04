import ScalarEncodingRank
import MatrixNetworkWidth

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open SiteTensor
noncomputable section

/-- A square Boolean table with its two endpoints in a network. -/
structure BooleanEdge (I : Type) where
  dimension : Nat
  table : Fin dimension → Fin dimension → Bool
  endpoints : Fin 2 ↪ I

variable {I : Type} {J : Type*} {K : Type*} [Field K]

def BooleanEdge.encode (e : BooleanEdge I) (code : Bool → K) : MatrixEdge I K :=
  ⟨e.dimension,Matrix.of (fun i j => code (e.table i j)),e.endpoints⟩

/-- Choose the larger of the two rational indicator ranks independently on
each edge. The choice is the same for every placement of the network. -/
def BooleanEdge.best (e : BooleanEdge I) : MatrixEdge I ℚ :=
  let b := decide ((indicatorMatrix ℚ e.table false).rank ≤ (indicatorMatrix ℚ e.table true).rank)
  ⟨e.dimension,indicatorMatrix ℚ e.table b,e.endpoints⟩

private theorem best_endpoints (e : BooleanEdge I) : e.best.endpoints = e.endpoints := rfl

theorem BooleanEdge.best_rank (e : BooleanEdge I) :
    e.best.coefficients.rank = rationalIndicatorRank e.table := by
  change (indicatorMatrix ℚ e.table (decide _)).rank =
    max (indicatorMatrix ℚ e.table true).rank (indicatorMatrix ℚ e.table false).rank
  by_cases h : (indicatorMatrix ℚ e.table false).rank ≤ (indicatorMatrix ℚ e.table true).rank
  · rw [decide_eq_true h,max_eq_left h]
  · rw [decide_eq_false h,max_eq_right (le_of_not_ge h)]

variable [Fintype I] [Nontrivial I]

/-- A rational indicator on each edge attains the largest network price over
all fields and independent scalar encodings of the separate Boolean tables. -/
theorem boolean_network_price_le {X : Type*} [PseudoMetricSpace X] (P : SpectralPlacementPrices K X)
    (p : I ↪ X) (labels : List J) (edge : J → BooleanEdge I) (code : J → Bool → K)
    (positive : ∀ j ∈ labels, 0 < ((edge j).encode (code j)).coefficients.rank) :
    P.price (matrixNetwork (labels.map fun j => (edge j).encode (code j))) p ≤
      (labels.map fun j => dist (p ((edge j).endpoints 0)) (p ((edge j).endpoints 1)) *
        Real.logb 2 (rationalIndicatorRank (edge j).table)).sum := by
  rw [matrix_network_price P p _ (by
    rintro _ h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact positive j hj),List.map_map]
  induction labels with
  | nil => simp
  | cons j rest ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply]
    apply add_le_add _ (ih (fun i hi => positive i (List.mem_cons_of_mem _ hi)))
    apply mul_le_mul_of_nonneg_left _ dist_nonneg
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast positive j (List.mem_cons_self ..))
      (by exact_mod_cast scalar_rank_le_rational_indicator_rank (edge j).table (code j))

theorem boolean_network_best_price {X : Type*} [PseudoMetricSpace X] (P : SpectralPlacementPrices ℚ X)
    (p : I ↪ X) (labels : List J) (edge : J → BooleanEdge I)
    (positive : ∀ j ∈ labels, 0 < rationalIndicatorRank (edge j).table) :
    P.price (matrixNetwork (labels.map fun j => (edge j).best)) p =
      (labels.map fun j => dist (p ((edge j).endpoints 0)) (p ((edge j).endpoints 1)) *
        Real.logb 2 (rationalIndicatorRank (edge j).table)).sum := by
  rw [matrix_network_price P p _ (by
    rintro _ h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    simpa only [BooleanEdge.best_rank] using positive j hj),List.map_map]
  simp only [Function.comp_def,BooleanEdge.best_rank,best_endpoints]

/-- On a Euclidean flat the maximum is the normalized Gaussian mean width of
the subset sums of the edge vectors weighted by the optimal log ranks. -/
theorem boolean_network_best_mean_width {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MetricSpace X]
    (P : SpectralPlacementPrices ℚ X) (embed : E → X) (isometry : Isometry embed)
    (p : I ↪ E) (labels : List J) (edge : J → BooleanEdge I)
    (positive : ∀ j ∈ labels, 0 < rationalIndicatorRank (edge j).table) :
    let vectors := labels.map fun j =>
      Real.logb 2 (rationalIndicatorRank (edge j).table) • (p ((edge j).endpoints 0) - p ((edge j).endpoints 1))
    P.price (matrixNetwork (labels.map fun j => (edge j).best)) (embed ∘ p) =
      meanWidth (subsetSums vectors) (subsetSums_nonempty vectors) := by
  have h := matrix_network_mean_width P embed isometry p (labels.map fun j => (edge j).best)
    (by
      rintro _ h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      simpa only [BooleanEdge.best_rank] using positive j hj)
  simpa only [List.map_map,Function.comp_def,BooleanEdge.best_rank,best_endpoints] using h

#print axioms BooleanEdge.best_rank
#print axioms boolean_network_price_le
#print axioms boolean_network_best_price
#print axioms boolean_network_best_mean_width
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
