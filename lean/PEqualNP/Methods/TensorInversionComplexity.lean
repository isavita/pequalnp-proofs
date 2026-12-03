import PEqualNP.Methods.MarkovRank
import PEqualNP.Methods.RecoveredDropPowers

/-! The optimal number of NOT gates on a conjunction of independent copies is
determined by recovered drops and by the output at the all-true input. -/
namespace PEqualNP.Methods.TensorInversionComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open PEqualNP.Methods.RecoveredDrops PEqualNP.Methods.TensorNotCount

/-- Completed output decreases before or at x. The last decrease can still be
waiting for its return to acceptance. -/
private def fallen {α : Type*} [Preorder α] (f : α → Bool) (x : α) : ℕ → Prop
  | 0 => True
  | k+1 => ∃ a b c, Returns f k a b ∧ b ≤ c ∧ f c = false ∧ c ≤ x

private lemma fallen_mono {α : Type*} [Preorder α] {f : α → Bool} {x y : α} (xy : x ≤ y) :
    ∀ k, fallen f x k → fallen f y k := by
  rintro (_ | k) h
  · trivial
  · obtain ⟨a,b,c,chain,bc,fc,cx⟩ := h
    exact ⟨a,b,c,chain,bc,fc,cx.trans xy⟩

private lemma fallen_step {α : Type*} [Preorder α] {f : α → Bool} {x y : α}
    (xy : x ≤ y) (fx : f x = true) (fy : f y = false) :
    ∀ k, fallen f x k → fallen f y (k+1) := by
  rintro (_ | k) h
  · exact ⟨x,x,y,.base le_rfl fx fx,xy,fy,le_rfl⟩
  · obtain ⟨a,b,c,chain,bc,fc,cx⟩ := h
    exact ⟨a,x,y,.step chain bc cx fc fx,xy,fy,le_rfl⟩

/-- The last outstanding decrease can add one to the rank when the all-true
input is rejected. -/
theorem circuit_of_return_bound {n D : ℕ} (f : (Fin n → Bool) → Bool)
    (cap : ∀ {k a b}, Returns f k a b → k ≤ D) :
    ∃ C : Circuit, FanInTwo C ∧ notCount C ≤ Nat.clog 2 (D+(if f ⊤ = true then 0 else 1)+1) ∧
      ∀ x, C.eval (List.ofFn x) = f x := by
  classical
  let limit := D + (if f ⊤ = true then 0 else 1)
  let rank (x : Fin n → Bool) := Nat.findGreatest (fallen f x) limit
  have all (x : Fin n → Bool) : ∀ k, fallen f x k → k ≤ limit := by
    rintro (_ | k) h
    · exact Nat.zero_le _
    · obtain ⟨a,b,c,chain,bc,fc,_⟩ := h
      by_cases top : f ⊤ = true
      · simpa [limit,top] using cap (.step chain bc (le_top (a := c)) fc top)
      · simpa [limit,top] using Nat.succ_le_succ (cap chain)
  apply MarkovRank.circuit_of_rank f rank
  · intro x y h
    exact Nat.findGreatest_mono_left (fallen_mono h) limit
  · intro x
    exact Nat.findGreatest_le limit
  · intro x y xy fx fy
    have prev : fallen f x (rank x) :=
      Nat.findGreatest_spec (Nat.zero_le limit) (show fallen f x 0 from trivial)
    have next := fallen_step xy fx fy _ prev
    exact Nat.le_findGreatest (all y _ next) next

private def blocks {t n : ℕ} (x : Fin (t*n) → Bool) (i : Fin t) (j : Fin n) : Bool :=
  x (finProdFinEquiv (i,j))

private def wires {t n : ℕ} (x : Fin t → Fin n → Bool) (i : Fin (t*n)) : Bool :=
  x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Numbers of NOT gates attained by fan-in-two circuits computing the conjunction. -/
def inversionCounts {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ) : Set ℕ :=
  {k | ∃ C : Circuit, FanInTwo C ∧ notCount C = k ∧
    ∀ x : Fin t → Fin n → Bool, C.eval (input x) = tensorAnd f x}

private lemma least_from_power {n t d : ℕ} {f : (Fin n → Bool) → Bool}
    (maximum : IsGreatest {k : ℕ | ∃ a b : Fin t → Fin n → Bool,
      Returns (allCopies f) k a b} d) :
    IsLeast (inversionCounts f t) (Nat.clog 2 (d+(if allCopies (t := t) f ⊤ = true then 0 else 1)+1)) := by
  let flat : (Fin (t*n) → Bool) → Bool := fun x => allCopies f (blocks x)
  have cap {k a b} (h : Returns flat k a b) : k ≤ d :=
    maximum.2 ⟨_,_,h.map blocks (fun _ _ xy i j => xy (finProdFinEquiv (i,j))) (fun _ => rfl)⟩
  obtain ⟨C,legal,count,works⟩ := circuit_of_return_bound flat (D := d) (fun h => cap h)
  have restored (x : Fin t → Fin n → Bool) : blocks (wires x) = x := by
    funext i j
    simp [blocks,wires]
  have correct (x : Fin t → Fin n → Bool) : C.eval (input x) = tensorAnd f x := by
    change C.eval (List.ofFn (wires x)) = allCopies f x
    rw [works]
    exact congrArg (allCopies f) (restored x)
  obtain ⟨a,b,hit⟩ := maximum.1
  have floor (C' : Circuit) (lg : FanInTwo C')
      (calcC : ∀ x : Fin t → Fin n → Bool, C'.eval (input x) = tensorAnd f x) :
      Nat.clog 2 (d+(if allCopies (t := t) f ⊤ = true then 0 else 1)+1) ≤ notCount C' := by
    have sorted : Monotone (wires (n := n) (t := t)) :=
      fun _ _ h i => h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    by_cases accepts : allCopies (t := t) f ⊤ = true
    · simp only [ite_eq_left accepts,Nat.add_zero]
      exact Nat.clog_le_of_le_pow (not_count hit wires sorted C' lg calcC)
    · simp only [ite_eq_right accepts]
      have no : allCopies (t := t) f ⊤ = false := Bool.eq_false_iff.mpr accepts
      exact Nat.clog_le_of_le_pow (not_count_with_last hit le_top no wires sorted C' lg calcC)
  exact ⟨⟨C,legal,le_antisymm count (floor C legal correct),correct⟩,
    fun _ ⟨C',lg,eq,hw⟩ => eq ▸ floor C' lg hw⟩

private lemma top_acceptance {n t : ℕ} (f : (Fin n → Bool) → Bool) :
    allCopies (t := t) f ⊤ = true ↔ t=0 ∨ f ⊤ = true := by
  simp only [allCopies,decide_eq_true_eq,Pi.top_apply]
  constructor
  · intro h
    by_cases ht : t=0
    · exact Or.inl ht
    · exact Or.inr (h ⟨0,by omega⟩)
  · rintro (rfl|h) i
    · exact Fin.elim0 i
    · exact h

/-- For a block attaining a maximum of d recovered drops, t independent copies
require exactly ceiling(log₂(td+e+1)) NOT gates. The final decrease e is one
when there is a copy and the all-true input is rejected. -/
theorem least_power {n d : ℕ} (f : (Fin n → Bool) → Bool)
    (maximum : IsGreatest {k : ℕ | ∃ a b, Returns f k a b} d) (t : ℕ) :
    IsLeast (inversionCounts f t) (Nat.clog 2 (t*d+(if t=0 ∨ f ⊤ = true then 0 else 1)+1)) := by
  simpa only [top_acceptance] using least_from_power (greatest_power maximum t)

/-- Largest recoverable-drop count on the Boolean cube, defaulting to zero for
a block which never accepts. -/
noncomputable def maximumRecovered {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ a b, Returns f k a b) n

theorem maximum_attained {n : ℕ} (f : (Fin n → Bool) → Bool) (accepts : ∃ x, f x = true) :
    IsGreatest {k : ℕ | ∃ a b, Returns f k a b} (maximumRecovered f) := by
  classical
  obtain ⟨x,fx⟩ := accepts
  refine ⟨Nat.findGreatest_spec (Nat.zero_le n) (show ∃ a b, Returns f 0 a b from
    ⟨x,x,.base le_rfl fx fx⟩),?_⟩
  rintro k ⟨a,b,h⟩
  have bound := RecoveredDropPowers.twice_returns_le_arity h
  exact Nat.le_findGreatest (show k ≤ n by omega) ⟨a,b,h⟩

private lemma never_accepts {n t : ℕ} {f : (Fin n → Bool) → Bool}
    (no : ¬ ∃ x, f x = true) : IsLeast (inversionCounts f t) 0 := by
  let flat : (Fin (t*n) → Bool) → Bool := fun x => allCopies f (blocks x)
  have constant (x) : flat x = decide (t=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [flat,allCopies,decide_eq_true_eq]
    constructor
    · intro h
      by_contra ht
      exact no ⟨_,h ⟨0,by omega⟩⟩
    · intro h i
      have impossible := i.isLt
      omega
  obtain ⟨C,lg,count,works⟩ := MarkovRank.circuit_of_rank (D := 0) flat (fun _ => 0)
    monotone_const (fun _ => le_rfl) (fun x y _ yes reject => by
      rw [constant x] at yes
      rw [constant y,yes] at reject
      contradiction)
  have zero : notCount C = 0 := Nat.eq_zero_of_le_zero (by simpa using count)
  refine ⟨⟨C,lg,zero,?_⟩,fun _ _ => Nat.zero_le _⟩
  intro x
  change C.eval (List.ofFn (wires x)) = allCopies f x
  rw [works]
  have eq : blocks (wires x) = x := by funext i j; simp [blocks,wires]
  exact congrArg (allCopies f) eq

/-- A final drop is available precisely when the conjunction has at least
one copy, the block accepts somewhere, and its all-true input is rejected. -/
noncomputable def finalDrop {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ) : ℕ := by
  classical
  exact if (∃ x, f x = true) ∧ t ≠ 0 ∧ f ⊤ = false then 1 else 0

/-- Exact inversion complexity for every finite Boolean block and every number of
independent copies, including empty conjunctions and constant functions. -/
theorem exact_inversion_count {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ) :
    IsLeast (inversionCounts f t) (Nat.clog 2 (t*maximumRecovered f + finalDrop f t + 1)) := by
  classical
  by_cases accepts : ∃ x, f x = true
  · have result := least_power f (maximum_attained f accepts) t
    by_cases empty : t=0 <;> cases b : f ⊤ <;> simpa [finalDrop,accepts,empty,b] using result
  · have zero : maximumRecovered f = 0 := by
      apply Nat.findGreatest_eq_zero_iff.mpr
      rintro k _ _ ⟨a,b,h⟩
      exact accepts ⟨a,h.first⟩
    simpa [finalDrop,accepts,zero] using (never_accepts (t := t) accepts)

/-- When the accepting inputs form a nonempty antichain below the top, any
positive number of independent copies needs exactly one NOT gate. -/
theorem antichain_power {n : ℕ} (f : (Fin n → Bool) → Bool)
    (nonempty : ∃ x, f x = true) (top : f ⊤ = false)
    (anti : ∀ x y, f x = true → f y = true → x ≤ y → x = y) {t : ℕ} (positive : 0 < t) :
    IsLeast (inversionCounts f t) 1 := by
  obtain ⟨x,hx⟩ := nonempty
  have maximum : IsGreatest {k : ℕ | ∃ a b, Returns f k a b} 0 := by
    refine ⟨⟨x,x,.base le_rfl hx hx⟩,?_⟩
    rintro k ⟨a,b,h⟩
    cases h with
    | base => exact le_rfl
    | @step k a u v w prev uv vw rejected fw =>
      have eq := anti _ _ prev.last fw (uv.trans vw)
      have same : u = v := le_antisymm uv (vw.trans_eq eq.symm)
      exact Bool.noConfusion ((same ▸ prev.last : f v = true).symm.trans rejected)
  have result := least_power f maximum t
  simpa [top,Nat.ne_of_gt positive,show Nat.clog 2 2 = 1 by decide] using result

/-- XOR for two ordinary input bits. -/
def pairXor (x : Fin 2 → Bool) : Bool := xor (x 0) (x 1)

/-- All pairs can be required to disagree using just one NOT gate, for any
positive number of pairs; a monotone circuit cannot compute this predicate. -/
theorem xor_pairs {t : ℕ} (positive : 0 < t) : IsLeast (inversionCounts pairXor t) 1 :=
  antichain_power pairXor ⟨![true,false],rfl⟩ (by decide) (by decide +kernel) positive

/-- Exact inversion complexity of every power of table 12604639589583310928. -/
theorem six_bit_power (t : ℕ) :
    IsLeast (inversionCounts RecoveredDropPowers.table t) (Nat.clog 2 (t*2+1)) := by
  have yes : RecoveredDropPowers.table ⊤ = true := by decide +kernel
  simpa [top_acceptance,yes] using least_from_power (RecoveredDropPowers.six_bit_greatest t)

/-- Two copies on twelve ordinary input bits have a circuit with exactly three
NOT gates, and every circuit for them uses at least three. -/
theorem six_bit_pair : IsLeast (inversionCounts RecoveredDropPowers.table 2) 3 :=
  six_bit_power 2

#print axioms circuit_of_return_bound
#print axioms maximum_attained
#print axioms exact_inversion_count
#print axioms least_power
#print axioms antichain_power
#print axioms xor_pairs
#print axioms six_bit_power
#print axioms six_bit_pair

end PEqualNP.Methods.TensorInversionComplexity
