import PEqualNP.Methods.BalancedSixInputCuts

/-! Average the logarithms of the ranks of a finite set of cuts, as in the
cut interpretation in §1 of the tensor manuscript. The capacity hypotheses
are explicit linear factorizations over each cut's boundary alphabet. -/

namespace PEqualNP.Methods.WeightedCutCapacity

open PEqualNP.DiagonalRestriction

variable {S E α β : Type*} [Fintype S] [Fintype E] [Fintype α] [Fintype β]

/-- The number of boundary bits visible to one cut. -/
def capacity (crosses : S → E → Bool) (bits : E → ℕ) (s : S) : ℕ :=
  ∑ e, if crosses s e then bits e else 0

/-- An edge receives the sum of the weights of the cuts it crosses. -/
def edgeWeight {R : Type*} [AddCommMonoid R] (crosses : S → E → Bool) (w : S → R) (e : E) : R :=
  ∑ s, if crosses s e then w s else 0

/-- Multiply the rank bounds for an arbitrary family of possibly overlapping,
integer-weighted cuts. Each boundary bit is charged once per crossing cut,
with its multiplicity. -/
theorem product_capacity (K : Type*) [Field K] (A : S → α → β → Bool)
    (crosses : S → E → Bool) (bits : E → ℕ) (w : S → ℕ) (t : ℕ)
    (factors : ∀ s, HasLinearFactorization (incidenceMatrix K (tensorPowerTable (A s) t))
      (2 ^ capacity crosses bits s)) :
    (∏ s, (incidenceMatrix K (A s)).rank ^ (t * w s)) ≤
      2 ^ ∑ e, bits e * edgeWeight crosses w e := by
  classical
  calc
    (∏ s, (incidenceMatrix K (A s)).rank ^ (t*w s)) ≤
        ∏ s, 2 ^ (capacity crosses bits s * w s) := by
      apply Finset.prod_le_prod
      intro s _
      have h := (tensorPowerTable_linearCut_iff K (A s) t _).mp (factors s)
      simpa only [pow_mul] using Nat.pow_le_pow_left h (w s)
    _ = 2 ^ ∑ s, capacity crosses bits s * w s := Finset.prod_pow_eq_pow_sum _ _ _
    _ = _ := by
      congr 1
      simp only [capacity,edgeWeight,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro s _
      cases crosses s e <;> simp

/-- For arbitrary nonnegative real cut weights, the total weighted log rank
is bounded by the total bit length, measuring each edge by its cut weight. -/
theorem weighted_log_capacity (K : Type*) [Field K] (A : S → α → β → Bool)
    (crosses : S → E → Bool) (bits : E → ℕ) (w : S → ℝ) (nonneg : ∀ s, 0 ≤ w s) (t : ℕ)
    (factors : ∀ s, HasLinearFactorization (incidenceMatrix K (tensorPowerTable (A s) t))
      (2 ^ capacity crosses bits s)) :
    (t : ℝ) * (∑ s, w s * Real.logb 2 ((incidenceMatrix K (A s)).rank : ℝ)) ≤
      ∑ e, (bits e : ℝ) * edgeWeight crosses w e := by
  classical
  have perCut (s : S) : (t : ℝ) * Real.logb 2 ((incidenceMatrix K (A s)).rank : ℝ) ≤
      (capacity crosses bits s : ℝ) := by
    let r := (incidenceMatrix K (A s)).rank
    by_cases zero : r = 0
    · change (t : ℝ) * Real.logb 2 (r : ℝ) ≤ _
      simp [zero]
    · have h := (tensorPowerTable_linearCut_iff K (A s) t _).mp (factors s)
      have hr : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
      have realCap : (r : ℝ)^t ≤ (2 : ℝ)^capacity crosses bits s := by exact_mod_cast h
      have logged := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hr t) realCap
      simpa only [r,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),mul_one] using logged
  calc
    _ = ∑ s, w s * ((t : ℝ) * Real.logb 2 ((incidenceMatrix K (A s)).rank : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ ∑ s, w s * (capacity crosses bits s : ℝ) :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (perCut s) (nonneg s))
    _ = _ := by
      simp only [capacity,edgeWeight,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro s _
      cases crosses s e <;> simp [mul_comm]

/-- Each balanced split appears once, with bit zero on the left. -/
abbrev BalancedCut := {s : Finset (Fin 6) // s.card = 3 ∧ 0 ∈ s}

def separated (s : BalancedCut) (u v : Fin 6) : Bool := decide (u ∈ s.1) != decide (v ∈ s.1)

private theorem count_separators : ∀ u v : Fin 6, (∑ s : BalancedCut, if separated s u v then 1 else 0) ≤ (6 : ℕ) := by
  decide +kernel

private theorem rank_product : (∏ s : BalancedCut, BalancedSixInputCuts.rankBase s.1) = 11250000 := by
  decide +kernel

/-- Suppose the same wires between the six bit sites support the linear
factorizations of all ten balanced cuts. For t copies, their total binary
width B satisfies 11,250,000^t ≤ 2^(6B), over every field. -/
theorem sixInput_total_bits (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (endpoints : ι → Fin 6 × Fin 6) (bits : ι → ℕ) (t : ℕ)
    (factors : ∀ s : BalancedCut, HasLinearFactorization
      (incidenceMatrix K (tensorPowerTable (BalancedSixInputCuts.table s.1) t))
      (2 ^ capacity (fun c e => separated c (endpoints e).1 (endpoints e).2) bits s)) :
    11250000 ^ t ≤ 2 ^ (6 * ∑ e, bits e) := by
  classical
  let A (s : BalancedCut) := BalancedSixInputCuts.table s.1
  let cross (s : BalancedCut) (e : ι) := separated s (endpoints e).1 (endpoints e).2
  have base (s : BalancedCut) : (incidenceMatrix K (A s)).rank = BalancedSixInputCuts.rankBase s.1 := by
    have h := (BalancedSixInputCuts.tensorPower_profile K s.1 s.2.1 s.2.2 1).1
    simpa only [tensorPowerTable_rank,pow_one,A] using h
  have bound := product_capacity K A cross bits (fun _ => 1) t factors
  have product : (∏ s : BalancedCut, (incidenceMatrix K (A s)).rank ^ (t * 1)) = 11250000 ^ t := by
    simp only [Nat.mul_one,base,Finset.prod_pow,rank_product]
  rw [product] at bound
  apply bound.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [Nat.mul_comm 6]
  exact Nat.mul_le_mul_left _ (count_separators (endpoints e).1 (endpoints e).2)

end PEqualNP.Methods.WeightedCutCapacity
