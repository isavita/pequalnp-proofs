import PartitionComparison

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates

/-- A row and column selection pulls a cover back along arbitrary maps. -/
theorem HasRectangleCover.pullback {I J I' J' : Type*} {A : I → J → Bool} {k : Nat}
    (h : HasRectangleCover A k) (rowMap : I' → I) (colMap : J' → J) :
    HasRectangleCover (fun i j => A (rowMap i) (colMap j)) k := by
  obtain ⟨row,col,cover⟩ := h
  exact ⟨fun i => row (rowMap i),fun j => col (colMap j),fun i j => cover _ _⟩

/-- The same selection preserves disjointness of the rectangles. -/
theorem HasRectanglePartition.pullback {I J I' J' : Type*} {A : I → J → Bool} {k : Nat}
    (h : HasRectanglePartition A k) (rowMap : I' → I) (colMap : J' → J) :
    HasRectanglePartition (fun i j => A (rowMap i) (colMap j)) k := by
  obtain ⟨row,col,cover,unique⟩ := h
  exact ⟨fun i => row (rowMap i),fun j => col (colMap j),fun i j => cover _ _,
    fun i j => unique (rowMap i) (colMap j)⟩

namespace SixTable

/-- Any larger Boolean table containing a signed atlas table inherits both
its minimum overlapping cover size and its minimum disjoint partition size
as lower bounds. The row and column maps may repeat indices. -/
theorem atlas_restriction_bounds {I J : Type*} (A : I → J → Bool)
    (rows : Fin 6 → I) (cols : Fin 6 → J) {bits c p : Nat} {b : Bool}
    (agreement : ∀ i j, A (rows i) (cols j) = (truthTable bits i j != b))
    (hc : coverLookup bits b = some c) (hp : partitionLookup bits b = some p) :
    (∀ k, HasRectangleCover A k → c ≤ k) ∧
      (∀ k, HasRectanglePartition A k → p ≤ k) := by
  have eq : (fun i j => A (rows i) (cols j)) = (fun i j => truthTable bits i j != b) :=
    funext fun i => funext (agreement i)
  exact ⟨fun k h => (cover_lookup_exact hc).2 k (eq ▸ h.pullback rows cols),
    fun k h => (partition_lookup_exact hp).2 k (eq ▸ h.pullback rows cols)⟩

end SixTable

/-- A positive-rank minor selected at the two sites gives a price lower
bound for the entire coefficient matrix at those same sites. -/
theorem matrix_price_lower_of_selection {I J : Type} [Fintype I] [Fintype J]
    {K X : Type*} [Field K] [PseudoMetricSpace X] (M : Matrix I I K) (rows cols : J → I)
    (pos : 0 < (M.submatrix rows cols).rank)
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    dist (p 0) (p 1) * Real.logb 2 (M.submatrix rows cols).rank ≤ P.price (tableTensor M) p := by
  have sub := Matrix.rank_submatrix_le M rows cols
  rw [table_price_rank _ (pos.trans_le sub)]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast pos) (by exact_mod_cast sub)

#print axioms HasRectangleCover.pullback
#print axioms HasRectanglePartition.pullback
#print axioms SixTable.atlas_restriction_bounds
#print axioms matrix_price_lower_of_selection
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
