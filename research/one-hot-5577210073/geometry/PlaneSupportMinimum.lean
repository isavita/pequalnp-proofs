import PlaneFivePrice
import TriangularSupportPrice
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign.PlaneFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def hasNonincidenceSupport {K : Type*} [Zero K] (M : Matrix (Fin 31) (Fin 31) K) : Prop :=
  ∀ i j, M i j ≠ 0 ↔ nonincidence i j = true

private def row3 : Fin 3 → Fin 31 := ![0,1,2]
private def col3 : Fin 3 → Fin 31 := ![8,1,0]

/-- Every possible coefficient matrix with exactly this support has rank at least three. -/
theorem support_rank_lower {K : Type*} [Field K] (M : Matrix (Fin 31) (Fin 31) K)
    (support : hasNonincidenceSupport M) : 3 ≤ M.rank := by
  have diag : ∀ i, nonincidence (row3 i) (col3 i) = true := by decide +kernel
  have low : ∀ i j, j < i → nonincidence (row3 i) (col3 j) = false := by decide +kernel
  apply triangular_selection_rank M row3 col3 _ (fun i => (support _ _).mpr (diag i))
  intro i j h
  by_contra nz
  have yes := (support _ _).mp nz
  rw [low i j h] at yes
  contradiction

private def lineCoordinates : Array Nat := #[26,5,56,36,66,105,101,86,41,71,121,30,46,61,16,6,106,21,31,51,76,96,1,81,55,80,11,25,91,111,116]
private def pointCoordinates : Array Nat := #[1,36,11,16,121,26,106,101,51,91,46,30,31,41,71,86,6,105,66,96,116,25,21,56,81,61,5,76,55,80,111]

private def component (code k : Nat) := code / 5^k % 5

private def leftNat (i : Fin 31) (t : Fin 3) := component lineCoordinates[i.val]! t.val
private def rightNat (t : Fin 3) (j : Fin 31) := component pointCoordinates[j.val]! t.val
private def dotNat (i j : Fin 31) :=
  leftNat i 0 * rightNat 0 j + leftNat i 1 * rightNat 1 j + leftNat i 2 * rightNat 2 j

/-- Pair projective line coordinates with point coordinates in the five-element field. -/
def coordinateMatrix : Matrix (Fin 31) (Fin 31) (ZMod 5) := Matrix.of fun i j => (dotNat i j : ZMod 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coordinate_support : hasNonincidenceSupport coordinateMatrix := by
  have finiteCheck : ∀ i j : Fin 31, (¬ 5 ∣ dotNat i j) ↔ nonincidence i j = true := by decide +kernel
  intro i j
  simpa [coordinateMatrix,ZMod.natCast_eq_zero_iff] using finiteCheck i j

set_option maxHeartbeats 1200000 in
theorem coordinate_rank : coordinateMatrix.rank = 3 := by
  refine Nat.le_antisymm ?_ (support_rank_lower coordinateMatrix coordinate_support)
  let L : Matrix (Fin 31) (Fin 3) (ZMod 5) := Matrix.of fun i t => (leftNat i t : ZMod 5)
  let R : Matrix (Fin 3) (Fin 31) (ZMod 5) := Matrix.of fun t j => (rightNat t j : ZMod 5)
  have fac : L * R = coordinateMatrix := by
    ext i j
    simp [L,R,coordinateMatrix,dotNat,Matrix.mul_apply,Fin.sum_univ_succ,add_assoc]
  rw [← fac]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- Every field and every nonzero assignment on the prescribed support obey the same price lower bound. -/
theorem support_price_lower {K X : Type*} [Field K] [PseudoMetricSpace X]
    (M : Matrix (Fin 31) (Fin 31) K) (support : hasNonincidenceSupport M)
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    dist (p 0) (p 1) * Real.logb 2 3 ≤ P.price (tableTensor M) p := by
  have bound := support_rank_lower M support
  rw [table_price_rank _ (by omega)]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast bound)

/-- The projective coordinate pairing attains the support lower bound at every placement. -/
theorem coordinate_price {X : Type*} [PseudoMetricSpace X]
    (P : SpectralPlacementPrices (ZMod 5) X) (p : Fin 2 ↪ X) :
    P.price (tableTensor coordinateMatrix) p = dist (p 0) (p 1) * Real.logb 2 3 := by
  rw [table_price_rank _ (by rw [coordinate_rank]; decide), coordinate_rank]
  norm_num

#print axioms support_rank_lower
#print axioms coordinate_support
#print axioms coordinate_rank
#print axioms support_price_lower
#print axioms coordinate_price
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign.PlaneFive
