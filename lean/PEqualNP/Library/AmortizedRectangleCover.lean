import PEqualNP.Library.FractionalRectangleProduct
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Amortized rectangle cover number

An optimal pair of rational covering and packing certificates determines
the per-copy limiting cost in bits of covering independent repetitions.
The finite bound retains the overhead from rounding the multicover.
-/

namespace PEqualNP.TensorRectangleCertificate

open Filter
open scoped Topology BigOperators

private lemma finite_cover {X Y : Type*} [Fintype X] (A : X → Y → Bool) :
    ∃ k, ∃ (left : Fin k → Set X) (right : Fin k → Set Y), Covers A left right := by
  classical
  let e := Fintype.equivFin X
  refine ⟨Fintype.card X, fun j => {e.symm j}, fun j => {y | A (e.symm j) y = true}, ?_⟩
  intro x y
  constructor
  · intro h
    exact ⟨e x, by simp, by simpa using h⟩
  · rintro ⟨j,hx,hy⟩
    change x = e.symm j at hx
    rw [hx]
    exact hy

/-- The minimum number of rectangles covering exactly the accepted cells. -/
noncomputable def rectangleCoverNumber {X Y : Type*} [Fintype X] (A : X → Y → Bool) : ℕ := by
  classical exact Nat.find (finite_cover A)

private lemma minimum_spec {X Y : Type*} [Fintype X] (A : X → Y → Bool) :
    HasCoverNumber A (rectangleCoverNumber A) := by
  classical
  exact ⟨Nat.find_spec (finite_cover A), fun _ L R h => Nat.find_min' (finite_cover A) ⟨L,R,h⟩⟩

private lemma binomial_first (a b n : ℕ) :
    a^(n+1) + (n+1)*b*a^n ≤ (a+b)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a^(n+1+1) + (n+1+1)*b*a^(n+1) ≤ (a^(n+1)+(n+1)*b*a^n)*(a+b) := by
        simp only [pow_succ]
        nlinarith [Nat.zero_le ((n+1)*b*b*a^n)]
      _ ≤ (a+b)^(n+1+1) := by simpa only [pow_succ] using Nat.mul_le_mul_right (a+b) ih

private lemma rounding_budget {M S E t : ℕ} (hS : 0 < S) (hSM : S ≤ M)
    (ht : 0 < t) (hE : E < 2^t) :
    E * (M-S)^((M/S+1)*t) < M^((M/S+1)*t) := by
  let a := M-S
  let h := M/S
  have add : a+S=M := Nat.sub_add_cancel hSM
  have fits : a ≤ (h+1)*S := by
    have bigger := Nat.lt_mul_div_succ M hS
    dsimp [h,a]
    rw [Nat.mul_comm] at bigger
    omega
  have twice : 2*a^(h+1) ≤ M^(h+1) := by
    calc
      2*a^(h+1) = a^(h+1)+a*a^h := by rw [pow_succ]; ring
      _ ≤ a^(h+1)+(h+1)*S*a^h := Nat.add_le_add_left (Nat.mul_le_mul_right _ fits) _
      _ ≤ M^(h+1) := add ▸ binomial_first a S h
  change E * a^((h+1)*t) < M^((h+1)*t)
  rw [pow_mul, pow_mul]
  by_cases ha : a=0
  · simp only [ha, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.ne_of_gt ht), Nat.mul_zero]
    exact pow_pos (pow_pos (lt_of_lt_of_le hS hSM) _) _
  · calc
      E*(a^(h+1))^t < 2^t*(a^(h+1))^t :=
        Nat.mul_lt_mul_of_pos_right hE (pow_pos (pow_pos (Nat.pos_of_ne_zero ha) _) _)
      _ = (2*a^(h+1))^t := (mul_pow _ _ _).symm
      _ ≤ (M^(h+1))^t := Nat.pow_le_pow_left twice _

private lemma power_support_bound (E n : ℕ) : E^n < 2^(E*n+1) := by
  calc
    E^n ≤ (2^E)^n := Nat.pow_le_pow_left E.lt_two_pow_self.le _
    _ = 2^(E*n) := (pow_mul _ _ _).symm
    _ < 2^(E*n+1) := by rw [pow_succ]; have := Nat.two_pow_pos (E*n); omega

private lemma price_limit {c : ℕ → ℕ} {a P : ℝ} (ha : 0 < a) (hP : 0 < P)
    (bounds : ∀ n : ℕ, 1 ≤ n → a^n ≤ (c n : ℝ) ∧ (c n : ℝ) ≤ P*n*a^n) :
    Tendsto (fun n : ℕ => Real.log (c n) / (n : ℝ)) atTop (𝓝 (Real.log a)) := by
  have logDiv : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    have slow : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact slow.comp tendsto_natCast_atTop_atTop
  have error := (tendsto_const_div_atTop_nhds_zero_nat (Real.log P)).add logDiv
  have envelope : Tendsto (fun n : ℕ => Real.log a + (Real.log P / n + Real.log n / n)) atTop
      (𝓝 (Real.log a)) := by simpa using tendsto_const_nhds.add error
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds envelope
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := Real.log_le_log (pow_pos ha n) (bounds n hn).1
    rw [Real.log_pow] at h
    exact (le_div_iff₀ pos).mpr (by simpa [mul_comm] using h)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := Real.log_le_log (lt_of_lt_of_le (pow_pos ha n) (bounds n hn).1) (bounds n hn).2
    rw [Real.log_mul (mul_pos hP pos).ne' (pow_pos ha n).ne',
      Real.log_mul hP.ne' pos.ne', Real.log_pow] at h
    apply (div_le_iff₀ pos).mpr
    convert h using 1
    field_simp
    ring

/-- Suppose feasible rational cover and packing weights have the same total
`m / s = d / b`. For `n` copies every cover has at least `(m / s)^n`
rectangles. Rounding gives a linear overhead and the limiting price per copy
is exactly `log₂ (m / s)`. -/
theorem amortizedCoverPrice {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : X → Y → Bool) {m s d b : ℕ} (multi : MultiCover A m s) (pack : RectanglePacking A d b)
    (hs : 0 < s) (hb : 0 < b) (hsm : s ≤ m) (balanced : (d : ℝ)/b = (m : ℝ)/s) :
    let price := (m : ℝ)/s
    let count := fun n : ℕ => rectangleCoverNumber (tableProduct (fun _ : Fin n => A))
    (∀ n : ℕ, price^n ≤ (count n : ℝ) ∧
      count n ≤ (m^n / s^n + 1) * (acceptedCount A * n + 1)) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (count n) / (n : ℝ)) atTop (𝓝 (Real.logb 2 price)) := by
  classical
  let a := (m : ℝ)/s
  let e := acceptedCount A
  let c := fun n : ℕ => rectangleCoverNumber (tableProduct (fun _ : Fin n => A))
  change (∀ n : ℕ, a^n ≤ (c n : ℝ) ∧ c n ≤ (m^n / s^n + 1) * (e*n+1)) ∧ _
  have hsR : (0:ℝ)<s := by exact_mod_cast hs
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have aOne : 1 ≤ a := (one_le_div hsR).mpr (by exact_mod_cast hsm)
  have finite (n : ℕ) : a^n ≤ (c n : ℝ) ∧ c n ≤ (m^n / s^n+1)*(e*n+1) := by
    let A' := tableProduct (fun _ : Fin n => A)
    have f := fractionalProduct_bounds (fun _ : Fin n => A) (fun _ => d) (fun _ => b)
      (fun _ => m) (fun _ => s) (fun _ => pack) (fun _ => multi)
    have spec : HasCoverNumber A' (c n) := minimum_spec _
    obtain ⟨L,R,cover⟩ := spec.1
    have lo : d^n ≤ c n * b^n := by simpa using f.1 (c n) L R cover
    have loR : (d:ℝ)^n ≤ (c n:ℝ)*(b:ℝ)^n := by exact_mod_cast lo
    constructor
    · change ((m:ℝ)/s)^n ≤ _
      rw [← balanced, div_pow]
      exact (div_le_iff₀ (pow_pos hbR _)).mpr loR
    · have budget := rounding_budget (E := e^n) (pow_pos hs n) (Nat.pow_le_pow_left hsm n)
          (Nat.succ_pos _) (power_support_bound e n)
      obtain ⟨L',R',h⟩ := f.2 ((m^n / s^n+1)*(e*n+1)) (by simpa [e] using budget)
      exact spec.2 _ L' R' h
  refine ⟨finite, ?_⟩
  let P := 2*((e:ℝ)+1)
  have hP : 0 < P := by dsimp [P]; positivity
  have costs (n : ℕ) (hn : 1 ≤ n) : a^n ≤ (c n : ℝ) ∧ (c n : ℝ) ≤ P*n*a^n := by
    refine ⟨(finite n).1, ?_⟩
    have realUpper : (c n : ℝ) ≤ ((m^n / s^n : ℕ) + 1 : ℕ) * ((e:ℝ)*n+1) := by
      exact_mod_cast (finite n).2
    have quotient : ((m^n / s^n : ℕ):ℝ) ≤ a^n := by
      simpa [a, div_pow] using (Nat.cast_div_le (α := ℝ) (m := m^n) (n := s^n))
    have q : (((m^n / s^n + 1 : ℕ):ℝ)) ≤ 2*a^n := by
      push_cast
      linarith [show (1 : ℝ) ≤ a^n from one_le_pow₀ aOne]
    have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have linear : (e:ℝ)*n+1 ≤ ((e:ℝ)+1)*n := by linarith
    calc
      (c n:ℝ) ≤ _ := realUpper
      _ ≤ (2*a^n)*(((e:ℝ)+1)*n) := mul_le_mul q linear (by positivity) (by positivity)
      _ = P*n*a^n := by dsimp [P]; ring
  have lim := price_limit (lt_of_lt_of_le zero_lt_one aOne) hP costs
  have base := lim.div_const (Real.log 2)
  simpa only [Real.logb, div_right_comm, c, a] using base

end PEqualNP.TensorRectangleCertificate
