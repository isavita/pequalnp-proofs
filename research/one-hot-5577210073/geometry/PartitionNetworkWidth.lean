import SharpPartitionPrice
import BooleanNetworkPrices

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates

open SiteTensor
noncomputable section

variable {I : Type} [Fintype I] [Nontrivial I] {J K : Type*} [Field K]

/-- Disjoint rectangle budgets on independent Boolean edges bound the price at every placement. -/
theorem partition_network_price_le {X : Type*} [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : I ↪ X) (labels : List J)
    (edge : J → BooleanEdge I) (code : J → Bool → K) (k : J → Nat)
    (parts : ∀ j ∈ labels, HasRectanglePartition (edge j).table (k j))
    (positive : ∀ j ∈ labels, 0 < ((edge j).encode (code j)).coefficients.rank) :
    P.price (matrixNetwork (labels.map fun j => (edge j).encode (code j))) p ≤
      (labels.map fun j => dist (p ((edge j).endpoints 0)) (p ((edge j).endpoints 1)) *
        Real.logb 2 ((k j : ℝ) + 1)).sum := by
  rw [matrix_network_price P p _ (by
    rintro _ h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact positive j hj),List.map_map]
  induction labels with
  | nil => simp
  | cons j rest ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply]
    apply add_le_add _ (ih (fun i hi => parts i (List.mem_cons_of_mem _ hi))
      (fun i hi => positive i (List.mem_cons_of_mem _ hi)))
    apply mul_le_mul_of_nonneg_left _ dist_nonneg
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast positive j (List.mem_cons_self ..))
    exact_mod_cast partition_scalar_rank_le (parts j (List.mem_cons_self ..)) (code j)

def puncturedEdge (k : Nat) (ends : Fin 2 ↪ I) : BooleanEdge I :=
  ⟨k+1, fun i j => puncturedDiagonal k (finSuccEquiv k i) (finSuccEquiv k j), ends⟩

omit [Fintype I] [Nontrivial I] in
theorem punctured_edge_partition (k : Nat) (ends : Fin 2 ↪ I) :
    HasRectanglePartition (puncturedEdge k ends).table k := by
  obtain ⟨row,col,cover,unique⟩ := punctured_partition k
  let f := finSuccEquiv k
  exact ⟨fun i => row (f i),fun j => col (f j),fun i j => cover (f i) (f j),
    fun i j => unique (f i) (f j)⟩

def puncturedComplementEdge (K : Type*) [Field K] (k : Nat) (ends : Fin 2 ↪ I) : MatrixEdge I K :=
  (puncturedEdge k ends).encode (fun b => if b = false then 1 else 0)

omit [Fintype I] [Nontrivial I] in
private theorem puncturedEdgeRank (k : Nat) (ends : Fin 2 ↪ I) :
    (puncturedComplementEdge K k ends).coefficients.rank = k+1 := by
  change ((indicatorMatrix K (puncturedDiagonal k) false).submatrix (finSuccEquiv k) (finSuccEquiv k)).rank = k+1
  rw [Matrix.rank_submatrix,punctured_complement_rank]

omit [Fintype I] [Nontrivial I] in
private theorem puncturedEdgeEnds (k : Nat) (ends : Fin 2 ↪ I) :
    (puncturedComplementEdge K k ends).endpoints = ends := rfl

/-- One punctured diagonal per edge attains the bound simultaneously at every placement. -/
theorem punctured_network_price {X : Type*} [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : I ↪ X) (labels : List J)
    (ends : J → Fin 2 ↪ I) (k : J → Nat) :
    P.price (matrixNetwork (labels.map fun j => puncturedComplementEdge K (k j) (ends j))) p =
      (labels.map fun j => dist (p (ends j 0)) (p (ends j 1)) * Real.logb 2 ((k j : ℝ) + 1)).sum := by
  rw [matrix_network_price P p _ (by
    rintro _ h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rw [puncturedEdgeRank]
    exact Nat.succ_pos _)]
  simp only [List.map_map,Function.comp_def,puncturedEdgeRank,puncturedEdgeEnds,Nat.cast_add,Nat.cast_one]

/-- The sharp partition price is the normalized mean width of the subset sums of the weighted edge vectors. -/
theorem punctured_network_mean_width {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MetricSpace X]
    (P : SpectralPlacementPrices K X) (embed : E → X) (isometry : Isometry embed)
    (p : I ↪ E) (labels : List J) (ends : J → Fin 2 ↪ I) (k : J → Nat) :
    let vectors := labels.map fun j =>
      Real.logb 2 ((k j : ℝ) + 1) • (p (ends j 0) - p (ends j 1))
    P.price (matrixNetwork (labels.map fun j => puncturedComplementEdge K (k j) (ends j))) (embed ∘ p) =
      meanWidth (subsetSums vectors) (subsetSums_nonempty vectors) := by
  have h := matrix_network_mean_width P embed isometry p
    (labels.map fun j => puncturedComplementEdge K (k j) (ends j)) (by
      rintro _ h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      rw [puncturedEdgeRank]
      exact Nat.succ_pos _)
  simpa only [List.map_map,Function.comp_def,puncturedEdgeRank,puncturedEdgeEnds,Nat.cast_add,Nat.cast_one] using h

#print axioms partition_network_price_le
#print axioms punctured_edge_partition
#print axioms punctured_network_price
#print axioms punctured_network_mean_width
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
