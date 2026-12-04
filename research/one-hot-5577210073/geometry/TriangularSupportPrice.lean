import MatrixPrice
import Mathlib.LinearAlgebra.Matrix.Block

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates

/-- A triangular support restriction with a nonzero diagonal gives a rank lower bound over any field. -/
theorem triangular_selection_rank {I J K : Type*} [Fintype J] [Field K] {n : Nat}
    (M : Matrix I J K) (row : Fin n → I) (col : Fin n → J)
    (zeros : ∀ i j, j < i → M (row i) (col j) = 0)
    (diagonal : ∀ i, M (row i) (col i) ≠ 0) : n ≤ M.rank := by
  classical
  let B := M.submatrix row col
  have triangular : B.IsUpperTriangular := fun {i j} h => zeros i j h
  have nonzero : B.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular triangular]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => diagonal i
  have rank := Matrix.rank_of_det_ne_zero nonzero
  have bound := Matrix.rank_submatrix_le M row col
  change B.rank ≤ M.rank at bound
  simpa only [rank,Fintype.card_fin] using bound

/-- The same support pattern gives a two-site price bound for every permissible choice of coefficients. -/
theorem triangular_selection_price {I : Type} [Fintype I] {K X : Type*} [Field K] [PseudoMetricSpace X]
    {n : Nat} (hn : 0 < n) (M : Matrix I I K) (row col : Fin n → I)
    (zeros : ∀ i j, j < i → M (row i) (col j) = 0)
    (diagonal : ∀ i, M (row i) (col i) ≠ 0)
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    dist (p 0) (p 1) * Real.logb 2 n ≤ P.price (tableTensor M) p := by
  have bound := triangular_selection_rank M row col zeros diagonal
  rw [table_price_rank _ (lt_of_lt_of_le hn bound)]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hn) (by exact_mod_cast bound)

#print axioms triangular_selection_rank
#print axioms triangular_selection_price
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
