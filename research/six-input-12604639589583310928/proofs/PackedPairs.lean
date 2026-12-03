import FastBranches

namespace TableRestriction

open SynthesisBounds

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

def column64 : Nat := 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
def column65 : Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001

lemma column64_eq : column64 = ruler 64 65 := by decide +kernel
lemma column65_eq : column65 = ruler 65 64 := by decide +kernel

def leftRows (w : Nat) : Nat := (w % 2^64) * column64
def rightRows (w : Nat) : Nat := (w % 2^65) * column65

lemma tileAt (s n x i : Nat) (hs : 0 < s) :
    ((x % 2^s) * ruler s n).testBit i =
        if i/s < n then x.testBit (i%s) else false := by
  have e := testBit_repeat s (x % 2^s) (Nat.mod_lt _ (Nat.two_pow_pos _))
    n (i/s) (i%s) (Nat.mod_lt _ hs)
  rwa [Nat.div_add_mod, Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt _ hs),
    Bool.true_and] at e

lemma leftAt (w i : Nat) : (leftRows w).testBit i =
    if i/64 < 65 then w.testBit (i%64) else false := by
  rw [leftRows, column64_eq, tileAt _ _ _ _ (by decide)]
lemma rightAt (w i : Nat) : (rightRows w).testBit i =
    if i/65 < 64 then w.testBit (i%65) else false := by
  rw [rightRows, column65_eq, tileAt _ _ _ _ (by decide)]

def opposing (Z tab : Nat) : Nat :=
  leftRows (Z &&& tab) &&& rightRows (Z ^^^ (Z &&& tab))

def distinctPairs (w : Nat) : Nat := leftRows w ^^^ rightRows w

def coveredPairs : List Nat → Nat
  | [] => 0
  | w :: ws => distinctPairs w ||| coveredPairs ws

lemma memberPairs {w i : Nat} {ws : List Nat} (hw : w ∈ ws)
    (hd : (distinctPairs w).testBit i = true) : (coveredPairs ws).testBit i = true := by
  induction ws with
  | nil => simp at hw
  | cons a tl ih =>
    rw [coveredPairs, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hm
    · exact Or.inl hd
    · exact Or.inr (ih hm)

lemma separated_by_por {Z tab o a b d : Nat} {state : List Nat} {path}
    (hz : Z ≤ full64) (hp : PORSteps true Z (normZ true Z tab) o a b d state path) :
    opposing Z tab &&& coveredPairs state = opposing Z tab := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases row : (opposing Z tab).testBit i with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    simp only [opposing, Nat.testBit_and, leftAt, rightAt, Bool.and_eq_true] at row
    by_cases hi : i/64 < 65
    · by_cases hj : i/65 < 64
      · simp only [hi, hj, ite_true, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at row
        have hq : Z.testBit (i%65) = true ∧ tab.testBit (i%65) = false := by
          cases a : Z.testBit (i%65) <;> cases b : tab.testBit (i%65) <;> simp_all
        by_contra hn
        apply porSteps_pairFail hz rfl row.1.1 hq.1 row.1.2 hq.2 _ hp
        simp only [pairFail, ite_true, List.all_eq_true, beq_iff_eq]
        intro w hw
        by_contra ne
        apply hn
        apply memberPairs hw
        simp only [distinctPairs, Nat.testBit_xor, leftAt, rightAt, hi, hj, ite_true]
        cases he : w.testBit (i%64) <;> cases he' : w.testBit (i%65) <;> simp_all
      · simp [hj] at row
    · simp [hi] at row

end TableRestriction

