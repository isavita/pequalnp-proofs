import PEqualNP.Defs.Represents
import PEqualNP.Library.CircuitInputRestriction
import Mathlib.Logic.Equiv.Fin.Basic

namespace PEqualNP.OneHotSubtable
open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover Represents CircuitInputRestriction

variable {a b n m : Nat}

private def word (f : Fin a → Fin b → Bool) : BitVec (a*b) :=
  let values := List.ofFn fun i : Fin (a*b) => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  (BitVec.ofBoolListLE values).cast (by simp [values])

private theorem bit_word (f : Fin a → Fin b → Bool) (i : Fin (a*b)) :
    readBit i.val (word f) = f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
  simp only [word,readBit,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem word_zero (f : Fin a → Fin b → Bool) (empty : ∀ x y, f x y = false) :
    word f = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (bit_word f ⟨i,hi⟩).trans (by simp [empty])

private def grid (r : Fin a → Fin n) (c : Fin b → Fin m) : List (BitVec (a*b)) :=
  List.ofFn (fun u : Fin n => word (fun x (_ : Fin b) => decide (u = r x))) ++
  List.ofFn (fun v : Fin m => word (fun (_ : Fin a) y => decide (v = c y)))

private theorem grid_values (r : Fin a → Fin n) (c : Fin b → Fin m) (i : Fin (a*b)) :
    (grid r c).map (readBit i.val) = oneEach (r (finProdFinEquiv.symm i).1) (c (finProdFinEquiv.symm i).2) := by
  simp [grid,oneEach,List.map_ofFn,Function.comp_def,bit_word]

private theorem grid_allowed (r : Fin a ↪ Fin n) (c : Fin b ↪ Fin m)
    (w : BitVec (a*b)) (hw : w ∈ grid r c) :
    w = 0 ∨ w = oneWord ∨ w ∈ grid (@id (Fin a)) (@id (Fin b)) := by
  simp only [grid,List.mem_append,List.mem_ofFn] at hw ⊢
  rcases hw with ⟨u,rfl⟩ | ⟨v,rfl⟩
  · by_cases ex : ∃ x, r x = u
    · obtain ⟨x,rfl⟩ := ex
      exact Or.inr (Or.inr (Or.inl ⟨x,by simp⟩))
    · exact Or.inl (word_zero _ (fun x y => by simp [Ne.symm (fun h => ex ⟨x,h⟩)]))
  · by_cases ex : ∃ y, c y = v
    · obtain ⟨y,rfl⟩ := ex
      exact Or.inr (Or.inr (Or.inr ⟨y,by simp⟩))
    · exact Or.inl (word_zero _ (fun x y => by simp [Ne.symm (fun h => ex ⟨y,h⟩)]))

/-- Indices outside the selected row and column alphabets. -/
def vanishedInputs (r : Fin a → Fin n) (c : Fin b → Fin m) : Finset Nat :=
  Finset.range (n+m) \ ((Finset.univ.image fun x => (r x).val) ∪
    (Finset.univ.image fun y => n+(c y).val))

private theorem zero_on_subtable (r : Fin a → Fin n) (c : Fin b → Fin m) (k : Nat)
    (hk : k ∈ vanishedInputs r c) : k < (grid r c).length ∧ (grid r c).getD k 0 = 0 := by
  obtain ⟨inside,deleted⟩ := Finset.mem_sdiff.mp hk
  have bound : k < n+m := Finset.mem_range.mp inside
  have length : k < (grid r c).length := by simpa [grid] using bound
  refine ⟨length,?_⟩
  rw [List.getD_eq_getElem _ _ length]
  by_cases left : k < n
  · simp [grid,left]
    apply word_zero
    intro x y
    apply decide_eq_false
    intro same
    apply deleted
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,(congrArg Fin.val same).symm⟩)
  · simp [grid,List.getElem_append,left]
    apply word_zero
    intro x y
    apply decide_eq_false
    intro same
    apply deleted
    apply Finset.mem_union_right _
    refine Finset.mem_image.mpr ⟨y,Finset.mem_univ _,?_⟩
    have pos : k-n = (c y).val := congrArg Fin.val same
    omega

/-- Restrict both one-hot alphabets to chosen entries. Every OR gate with a
deleted input can be discounted, including when both its inputs are deleted. -/
theorem restrict_table (A : Fin n → Fin m → Bool) (r : Fin a ↪ Fin n) (c : Fin b ↪ Fin m)
    (on : ∃ x y, A (r x) (c y) = true) (off : ∃ x y, A (r x) (c y) = false)
    (C : Circuit) (mono : Monotone2 C) (rep : Represents A C) :
    ∃ D : Circuit, Monotone2 D ∧ ReadsBack (a+b) D ∧
      D.size + C.gates.countP (readsFixedZero (vanishedInputs r c)) ≤ C.size ∧
      Represents (fun x y => A (r x) (c y)) D := by
  let f (x : Fin a) (y : Fin b) := A (r x) (c y)
  let target := word f
  have paired (x : Fin a) (y : Fin b) :
      readBit (finProdFinEquiv (x,y)).val target = f x y := by
    simpa [target] using bit_word f (finProdFinEquiv (x,y))
  have nonconstant : target ≠ 0 ∧ target ≠ oneWord := by
    obtain ⟨x,y,h⟩ := on
    obtain ⟨u,v,h'⟩ := off
    constructor
    · intro same
      have hit := (paired x y).trans h
      simp [same,readBit] at hit
    · intro same
      have hit := (paired u v).trans h'
      have inside := (finProdFinEquiv (u,v)).isLt
      exact (by simpa [same,oneWord,readBit] using hit : a*b ≤ (finProdFinEquiv (u,v)).val).not_gt inside
  obtain ⟨D,hm,hr,hs,ok⟩ := restrict_with_gate_savings (grid (@id (Fin a)) (@id (Fin b))) (grid r c)
    (vanishedInputs r c) (grid_allowed r c) (zero_on_subtable r c) C mono target nonconstant (fun i => by
      rw [grid_values,bit_word]
      exact rep _ _)
  refine ⟨D,hm,by simpa [grid] using hr,hs,?_⟩
  intro x y
  have hx := ok (finProdFinEquiv (x,y))
  rw [grid_values, paired] at hx
  simpa only [Equiv.symm_apply_apply, id_eq] using hx

#print axioms restrict_table
end PEqualNP.OneHotSubtable
