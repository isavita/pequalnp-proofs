import PEqualNP.Methods.WireNetworkCuts
import PEqualNP.Methods.Balanced127281

namespace PEqualNP.Methods.SixSiteTensorWidth

open PEqualNP.DiagonalRestriction PEqualNP.Methods.WeightedCutCapacity PEqualNP.Methods.WireNetworkCuts

/-- The matrix of one six-site Boolean tensor across a balanced partition. -/
def flatten (f : (Fin 6 → Bool) → Bool) (s : BalancedCut) (x y : Fin 8) : Bool :=
  f (BalancedSixInputCuts.assignment s.val x y)

/-- Each site receives one input bit from each copy. -/
def copies (f : (Fin 6 → Bool) → Bool) {t : ℕ} (physical : Fin 6 → Fin t → Bool) : Bool :=
  decide (∀ i : Fin t, f (fun v => physical v i) = true)

private theorem separators : ∀ u v : Fin 6,
    (∑ s : BalancedCut, if separated s u v then 1 else 0) ≤ (6 : ℕ) := by
  decide +kernel

/-- The product of the ten balanced flattening ranks bounds the total
binary wire width of every six-site tensor network over a field. -/
theorem balanced_rank_product (K : Type*) [Field K] (f : (Fin 6 → Bool) → Bool)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ends : ι → Fin 6 × Fin 6)
    (bits : ι → ℕ) (t : ℕ) (localTensor : LocalTensor ends bits (Fin t → Bool) K)
    (computes : ∀ physical, contract ends bits localTensor physical = if copies f physical then 1 else 0) :
    (∏ s : BalancedCut, (incidenceMatrix K (flatten f s)).rank) ^ t ≤
      2 ^ (6 * ∑ e, bits e) := by
  classical
  let cross (s : BalancedCut) (e : ι) := separated s (ends e).1 (ends e).2
  have factors (s : BalancedCut) : HasLinearFactorization
      (incidenceMatrix K (tensorPowerTable (flatten f s) t)) (2 ^ capacity cross bits s) := by
    let side (v : Fin 6) := decide (v ∈ s.val)
    let row (x : Fin t → Fin 8) (v : Fin 6) (i : Fin t) := (x i).val.testBit ((s.val.filter (· < v)).card)
    let col (y : Fin t → Fin 8) (v : Fin 6) (i : Fin t) := (y i).val.testBit (((Finset.univ \ s.val).filter (· < v)).card)
    let physical (x y : Fin t → Fin 8) (v : Fin 6) := if side v then row x v else col y v
    have agrees (x y : Fin t → Fin 8) (i : Fin t) :
        (fun v => physical x y v i) = BalancedSixInputCuts.assignment s.val (x i) (y i) := by
      funext v
      by_cases h : v ∈ s.val <;> simp [physical,side,row,col,BalancedSixInputCuts.assignment,h]
    have entry (x y : Fin t → Fin 8) :
        copies f (physical x y) = tensorPowerTable (flatten f s) t x y := by
      rw [Bool.eq_iff_iff]
      simp only [copies,tensorPowerTable,flatten,decide_eq_true_eq,agrees]
      exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
    have matrix : (fun x y => contract ends bits localTensor (physical x y)) =
        incidenceMatrix K (tensorPowerTable (flatten f s) t) := by
      funext x y
      rw [computes,entry]
      rfl
    have fact := cut_factorization ends bits localTensor side row col
    change HasLinearFactorization (fun x y => contract ends bits localTensor (physical x y)) _ at fact
    rw [matrix] at fact
    exact fact
  have bound := product_capacity K (flatten f) cross bits (fun _ => 1) t factors
  simp only [Nat.mul_one,Finset.prod_pow] at bound
  apply bound.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [Nat.mul_comm 6]
  exact Nat.mul_le_mul_left _ (separators (ends e).1 (ends e).2)

def deskFunction (x : Fin 6 → Bool) : Bool :=
  (15872053248632290544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 4096 in
/-- The second six-input desk example gives a uniform lower bound of
(strictly) 4.09 bits per copy on every network with positive copy count. -/
theorem desk_wire_width (K : Type*) [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ends : ι → Fin 6 × Fin 6) (bits : ι → ℕ) (t : ℕ) (ht : 0 < t)
    (localTensor : LocalTensor ends bits (Fin t → Bool) K)
    (computes : ∀ physical, contract ends bits localTensor physical =
      if copies deskFunction physical then 1 else 0) :
    25401600 ^ t ≤ 2 ^ (6 * ∑ e, bits e) ∧ 409 * t < 100 * ∑ e, bits e := by
  classical
  have base (s : BalancedCut) : (incidenceMatrix K (flatten deskFunction s)).rank =
      Balanced127281.rankBase s.val := by
    have h := (Balanced127281.tensorPower_profile K s.val s.property.1 s.property.2 1).1
    have same : flatten deskFunction s = Balanced127281.table s.val := by
      funext x y
      rfl
    rw [same]
    simpa only [tensorPowerTable_rank,pow_one] using h
  have product : (∏ s : BalancedCut, Balanced127281.rankBase s.val) = 25401600 := by decide +kernel
  have bound := balanced_rank_product K deskFunction ends bits t localTensor computes
  simp only [base,product] at bound
  refine ⟨bound,?_⟩
  let B := ∑ e, bits e
  have fixed : 2 ^ (6 * 409) < 25401600 ^ 100 := by decide +kernel
  have low := Nat.pow_lt_pow_left fixed (Nat.ne_of_gt ht)
  have high := Nat.pow_le_pow_left bound 100
  have powers : 2 ^ ((6 * 409) * t) < 2 ^ ((6 * B) * 100) := by
    rw [pow_mul,pow_mul]
    exact Nat.lt_of_lt_of_le low (by simpa only [← pow_mul,Nat.mul_comm 100 t] using high)
  have exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powers
  change 409*t < 100*B
  omega

end PEqualNP.Methods.SixSiteTensorWidth
