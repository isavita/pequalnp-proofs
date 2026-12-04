import SymmetricDesignPrice
import Mathlib.Data.Fintype.Fin

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign.PlaneFive

def rows : List Nat := [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]

def nonincidence (i j : Fin 31) : Bool := !((rows.getD i.val 0).testBit j.val)

private def overlap : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (if a.testBit 0 = false ∧ b.testBit 0 = false then 1 else 0) +
      overlap n (a / 2) (b / 2)

private theorem card_overlap (n a b : Nat) :
    (Finset.univ.filter fun c : Fin n =>
      a.testBit c.val = false ∧ b.testBit c.val = false).card = overlap n a b := by
  induction n generalizing a b with
  | zero => simp [overlap]
  | succ n ih =>
    rw [Fin.card_filter_univ_succ']
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ, overlap, ih]
    rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem counts (i j : Fin 31) :
    overlap 31 (rows.getD i.val 0) (rows.getD j.val 0) = if i = j then 25 else 20 := by
  have check : ∀ u v : Fin 31,
      overlap 31 (rows.getD u.val 0) (rows.getD v.val 0) = if u = v then 25 else 20 := by
    decide +kernel
  exact check i j

theorem nonincidence_counts :
    (∀ i, (Finset.univ.filter fun j => nonincidence i j = true).card = 25) ∧
    (∀ i j, i ≠ j → (Finset.univ.filter fun c =>
      nonincidence i c = true ∧ nonincidence j c = true).card = 20) := by
  constructor
  · intro i
    simpa [nonincidence] using
      (card_overlap 31 (rows.getD i.val 0) (rows.getD i.val 0)).trans (counts i i)
  · intro i j ne
    simpa [nonincidence, ne] using
      (card_overlap 31 (rows.getD i.val 0) (rows.getD j.val 0)).trans (counts i j)

theorem nonincidence_rank (K : Type*) [Field K] (h : (5 : K) ≠ 0) :
    (indicator K nonincidence).rank = 31 := by
  apply indicator_rank nonincidence 25 20 nonincidence_counts.1 nonincidence_counts.2
  · change (25 : K) ≠ 0
    rw [show (25 : K) = 5 * 5 by norm_num1]
    exact mul_ne_zero h h
  · change (25 : K) - 20 ≠ 0
    rwa [show (25 : K) - 20 = 5 by ring]

theorem nonincidence_price {K X : Type*} [Field K] [PseudoMetricSpace X]
    (h : (5 : K) ≠ 0) (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor (indicator K nonincidence)) p =
      dist (p 0) (p 1) * Real.logb 2 31 := by
  have rank := nonincidence_rank K h
  rw [table_price_rank _ (by omega),rank]
  norm_num

#print axioms nonincidence_counts
#print axioms nonincidence_rank
#print axioms nonincidence_price
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign.PlaneFive
