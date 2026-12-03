import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Checking all selected row pairs with congruences

A position in a packed natural number records one pair of row indices. Its residues
modulo two coprime strides select its left and right rows. A bitwise exclusive-or
therefore records exactly the pairs distinguished by one binary observation.
-/

namespace PEqualNP.Methods.CoprimeRowMasks

def ruler (stride : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^stride * ruler stride n + 1

lemma testBit_repeat (stride x : Nat) (hx : x < 2^stride) (n i j : Nat) (hj : j < stride) :
    (x * ruler stride n).testBit (stride*i+j) = if i < n then x.testBit j else false := by
  induction n generalizing i with
  | zero => simp [ruler]
  | succ n ih =>
    have he : x * ruler stride (n+1) = 2^stride * (x * ruler stride n) + x := by
      rw [ruler, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    rw [he, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i =>
      have hi : ¬ stride*(i+1)+j < stride := by rw [Nat.mul_succ]; omega
      have ht : stride*(i+1)+j-stride = stride*i+j := by rw [Nat.mul_succ]; omega
      simpa only [hi, ite_false, ht, Nat.succ_lt_succ_iff] using ih i

lemma tileAt (s n x i : Nat) (hs : 0 < s) :
    ((x % 2^s) * ruler s n).testBit i =
        if i/s < n then x.testBit (i%s) else false := by
  have e := testBit_repeat s (x % 2^s) (Nat.mod_lt _ (Nat.two_pow_pos _))
    n (i/s) (i%s) (Nat.mod_lt _ hs)
  rwa [Nat.div_add_mod, Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt _ hs),
    Bool.true_and] at e

/-- Lay out one row mask in `repeats` blocks, each `stride` bits wide. -/
def copies (stride repeats w : Nat) : Nat := (w % 2^stride) * ruler stride repeats

def selected (m n pos neg : Nat) : Nat := copies m n pos &&& copies n m neg

def distinguished (m n : Nat) (w : Nat × Nat) : Nat := copies m n w.1 ^^^ copies n m w.2

def covered (m n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | w :: ws => distinguished m n w ||| covered m n ws

lemma covered_iff (m n i : Nat) (ws : List (Nat × Nat)) :
    (covered m n ws).testBit i = true ↔ ∃ w ∈ ws, (distinguished m n w).testBit i = true := by
  induction ws with
  | nil => simp [covered]
  | cons w ws ih =>
    simp [covered, Nat.testBit_or, ih]

lemma xor_iff (x y : Bool) : (x ^^ y) = true ↔ x ≠ y := by cases x <;> cases y <;> decide

/-- The packed equality checks every selected left-right pair for arbitrary coprime strides. -/
theorem allPairs {m n : Nat} (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n)
    (pos neg : Nat) (ws : List (Nat × Nat)) :
    selected m n pos neg &&& covered m n ws = selected m n pos neg ↔
    ∀ p < m, ∀ q < n, pos.testBit p = true → neg.testBit q = true →
      ∃ w ∈ ws, w.1.testBit p ≠ w.2.testBit q := by
  constructor
  · intro eq p hp q hq yes no
    let point := Nat.chineseRemainder co p q
    have limit : point.val < m*n := Nat.chineseRemainder_lt_mul co p q (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)
    have li : point.val / m < n := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using limit)
    have ri : point.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr limit
    have lp : point.val % m = p := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hp] using point.property.1
    have rq : point.val % n = q := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hq] using point.property.2
    have chosen : (selected m n pos neg).testBit point.val = true := by
      simp only [selected, Nat.testBit_and, copies, tileAt m n _ _ hm, tileAt n m _ _ hn,
        li,ri,ite_true,lp,rq,yes,no,Bool.and_self]
    have bit := congrArg (fun v : Nat => v.testBit point.val) eq
    simp only [Nat.testBit_and,chosen,Bool.true_and] at bit
    obtain ⟨w,hw,diff⟩ := (covered_iff _ _ _ _).mp bit
    refine ⟨w,hw,?_⟩
    simpa only [distinguished, Nat.testBit_xor, copies, tileAt m n _ _ hm,
      tileAt n m _ _ hn,li,ri,ite_true,lp,rq,xor_iff] using diff
  · intro pairs
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases row : (selected m n pos neg).testBit i with
    | false => simp
    | true =>
      simp only [Bool.true_and]
      simp only [selected,Nat.testBit_and,copies,tileAt m n _ _ hm,tileAt n m _ _ hn,Bool.and_eq_true] at row
      by_cases a : i/m < n
      · by_cases b : i/n < m
        · simp only [a,b,ite_true] at row
          obtain ⟨w,hw,ne⟩ := pairs (i%m) (Nat.mod_lt _ hm) (i%n) (Nat.mod_lt _ hn) row.1 row.2
          apply (covered_iff _ _ _ _).mpr
          refine ⟨w,hw,?_⟩
          simpa only [distinguished,Nat.testBit_xor,copies,tileAt m n _ _ hm,
            tileAt n m _ _ hn,a,b,ite_true,xor_iff] using ne
        · simp [b] at row
      · simp [a] at row

/-- Consecutive strides suffice for any positive finite row count on both sides. -/
theorem finiteRows {n : Nat} (hn : 0 < n) (pos neg : Nat) (hneg : neg < 2^n) (ws : List Nat) :
    selected n (n+1) pos neg &&& covered n (n+1) (ws.map fun w => (w,w)) = selected n (n+1) pos neg ↔
    ∀ p < n, ∀ q < n, pos.testBit p = true → neg.testBit q = true →
      ∃ w ∈ ws, w.testBit p ≠ w.testBit q := by
  rw [allPairs hn (Nat.succ_pos _) (by simp)]
  constructor
  · intro h p hp q hq a b
    obtain ⟨v,hv,ne⟩ := h p hp q (by omega) a b
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact ⟨w,hw,ne⟩
  · intro h p hp q hq a b
    have lt : q < n := by
      by_contra! beyond
      have e : q = n := by omega
      subst q
      simp [Nat.testBit_lt_two_pow hneg] at b
    obtain ⟨w,hw,ne⟩ := h p hp q lt a b
    exact ⟨(w,w), List.mem_map.mpr ⟨w,hw,rfl⟩,ne⟩

end PEqualNP.Methods.CoprimeRowMasks
