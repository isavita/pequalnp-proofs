import MatrixPrice

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open SiteTensor

/-- Two integer factorizations relate the original matrix and a diagonal matrix.
They remain valid after reducing the entries into any coefficient field. -/
structure IntegralReduction (A : Type) [Fintype A] [DecidableEq A] where
  diagonal : A → Int
  left : Matrix A A Int
  right : Matrix A A Int
  undoLeft : Matrix A A Int
  undoRight : Matrix A A Int

def IntegralReduction.Valid {A : Type} [Fintype A] [DecidableEq A]
    (w : IntegralReduction A) (M : Matrix A A Int) : Prop :=
  w.left * M * w.right = Matrix.diagonal w.diagonal ∧
    w.undoLeft * Matrix.diagonal w.diagonal * w.undoRight = M

def castTable (K : Type*) [Field K] {A : Type} (M : Matrix A A Int) : Matrix A A K :=
  M.map (Int.castRingHom K)

private theorem rank_sandwich {A : Type} [Fintype A] {K : Type*} [Field K]
    (L M R : Matrix A A K) : (L * M * R).rank ≤ M.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem IntegralReduction.field_rank {A : Type} [Fintype A] [DecidableEq A] {M : Matrix A A Int}
    {w : IntegralReduction A} (h : w.Valid M) (K : Type*) [Field K] [DecidableEq K] :
    (castTable K M).rank = ∑ i, if (w.diagonal i : K) = 0 then 0 else 1 := by
  have castDiagonal : castTable K (Matrix.diagonal w.diagonal) =
      Matrix.diagonal (fun i => (w.diagonal i : K)) := by
    apply Matrix.ext
    intro i j
    by_cases same : i = j <;> simp [castTable, Matrix.map_apply, same]
  have forward := congrArg (castTable K) h.1
  have backward := congrArg (castTable K) h.2
  have mul (a b : Matrix A A Int) : castTable K (a * b) = castTable K a * castTable K b :=
    Matrix.map_mul
  simp only [mul,castDiagonal] at forward backward
  have same : (castTable K M).rank = (Matrix.diagonal (fun i => (w.diagonal i : K))).rank := by
    apply Nat.le_antisymm
    · rw [← backward]; exact rank_sandwich _ _ _
    · rw [← forward]; exact rank_sandwich _ _ _
  rw [same, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases zero : (w.diagonal i : K) = 0 <;> simp [zero]

/-- Exact price of all entries of the integer table after scalar conversion to
a field, counting precisely the diagonal entries that survive in that field. -/
theorem IntegralReduction.price {A : Type} [Fintype A] [DecidableEq A] {M : Matrix A A Int}
    {w : IntegralReduction A} (h : w.Valid M) {K X : Type*} [Field K] [DecidableEq K]
    [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X)
    {r : Nat} (positive : 0 < r) (count : (∑ i, if (w.diagonal i : K) = 0 then 0 else 1) = r) :
    P.price (tableTensor (castTable K M)) p = dist (p 0) (p 1) * Real.logb 2 r := by
  have rank := (IntegralReduction.field_rank h K).trans count
  simpa [rank] using table_price_rank (castTable K M) (by simpa [rank] using positive) P p

#print axioms IntegralReduction.field_rank
#print axioms IntegralReduction.price
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
