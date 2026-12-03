import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import PEqualNP.MetaComplexity.Helpers.RepReads

/-! # Row and column profiles of tensor products in one-hot circuits

A profile is the Boolean function given by one row or one column. The
support of a product row is a Cartesian product of the factor supports.
Distinct nonempty supports in each factor therefore give distinct product
profiles. A one-hot circuit must distinguish all these profiles on both
sides using the wires that feed its output.
-/

namespace PEqualNP.OneHotTensorProfiles

open CircuitLowerBounds
open scoped BigOperators

def profiles {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) :
    Finset (Y → Bool) := Finset.univ.image A

def nonemptyProfiles {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) :
    Finset (Y → Bool) := (profiles A).erase (fun _ => false)

def zeroProfileCount {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : ℕ :=
  if (fun _ => false) ∈ profiles A then 1 else 0

private lemma count_profiles {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) :
    (nonemptyProfiles A).card + zeroProfileCount A = (profiles A).card := by
  classical
  by_cases h : (fun _ => false) ∈ profiles A
  · simpa [nonemptyProfiles, zeroProfileCount, h] using Finset.card_erase_add_one h
  · simp [nonemptyProfiles, zeroProfileCount, h]

private lemma count_seen {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool)
    (seen : Finset X) (agree : ∀ x z, x ∉ seen → z ∉ seen → ∀ y, A x y = A z y) :
    (profiles A).card ≤ seen.card + 1 := by
  classical
  have imageSize := Finset.card_image_le (s := seen) (f := A)
  by_cases h : ∀ x, x ∈ seen
  · have sub : profiles A ⊆ seen.image A := by
      intro f hf
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image_of_mem _ (h x)
    have := Finset.card_le_card sub
    omega
  · obtain ⟨z, hz⟩ := not_forall.mp h
    have sub : profiles A ⊆ insert (A z) (seen.image A) := by
      intro f hf
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
      by_cases hx : x ∈ seen
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
      · exact Finset.mem_insert.mpr (Or.inl (funext (agree x z hx hz)))
    have := Finset.card_le_card sub
    have := Finset.card_insert_le (A z) (seen.image A)
    omega

private theorem one_hot_reads {n m : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (correct : Represents.Represents A C) :
    (profiles A).card + (profiles (fun j i => A i j)).card ≤ C.size + 3 := by
  classical
  obtain ⟨S, hcard, hS⟩ := PEqualNP.MetaComplexity.RepReads.needed (n + m) C.gates fan {C.output}
  let L := (Finset.univ : Finset (Fin n)).filter fun i => i.val ∈ S
  let R := (Finset.univ : Finset (Fin m)).filter fun j => n + j.val ∈ S
  have same {u v : Fin n} {j k : Fin m}
      (equal : ∀ a ∈ S, (a = u.val ∨ a = n + j.val) ↔ (a = v.val ∨ a = n + k.val)) :
      A u j = A v k := by
    rw [← correct u j, ← correct v k, PEqualNP.MetaComplexity.RepReads.oneEach_eq,
      PEqualNP.MetaComplexity.RepReads.oneEach_eq]
    apply hS _ _ (by simp [PEqualNP.MetaComplexity.RepReads.inp])
      (by simp [PEqualNP.MetaComplexity.RepReads.inp]) _ _ (Finset.mem_singleton_self _)
    intro a ha
    simp only [PEqualNP.MetaComplexity.RepReads.inp_getD, Finset.mem_insert, Finset.mem_singleton, equal a ha]
  have rows : ∀ u v, u ∉ L → v ∉ L → ∀ j, A u j = A v j := by
    intro u v hu hv j
    have h1 : u.val ∉ S := by simpa [L] using hu
    have h2 : v.val ∉ S := by simpa [L] using hv
    apply same
    intro a ha
    have ne1 : a ≠ u.val := fun e => h1 (e ▸ ha)
    have ne2 : a ≠ v.val := fun e => h2 (e ▸ ha)
    simp [ne1, ne2]
  have cols : ∀ j k, j ∉ R → k ∉ R → ∀ i, A i j = A i k := by
    intro j k hj hk i
    have h1 : n + j.val ∉ S := by simpa [R] using hj
    have h2 : n + k.val ∉ S := by simpa [R] using hk
    apply same
    intro a ha
    have ne1 : a ≠ n + j.val := fun e => h1 (e ▸ ha)
    have ne2 : a ≠ n + k.val := fun e => h2 (e ▸ ha)
    simp [ne1, ne2]
  have inc : L.image (fun i => i.val) ∪ R.image (fun j => n + j.val) ⊆ S := by
    intro a ha
    rcases Finset.mem_union.mp ha with one | two
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp one
      exact (Finset.mem_filter.mp hi).2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp two
      exact (Finset.mem_filter.mp hj).2
  have split : Disjoint (L.image (fun i => i.val)) (R.image (fun j => n + j.val)) := by
    rw [Finset.disjoint_left]
    intro a hl hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j, _, e⟩ := Finset.mem_image.mp hr
    have := i.isLt
    omega
  have total := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint split,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at total
  rw [Finset.card_singleton] at hcard
  have left := count_seen A L rows
  have right := count_seen (fun j i => A i j) R cols
  change _ ≤ C.gates.length + 3
  omega

private lemma profile_data {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool)
    (p : ↥(nonemptyProfiles A)) : (∃ x, A x = p.val) ∧ ∃ y, p.val y = true := by
  have ⟨ne,mem⟩ := Finset.mem_erase.mp p.property
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp mem
  refine ⟨⟨x,hx⟩, ?_⟩
  by_contra! h
  apply ne
  funext y
  cases v : p.val y
  · rfl
  · exact False.elim (h y v)

private lemma coordinate_true {I : Type*} [DecidableEq I] {Y : I → Type*}
    {a b : ∀ i, Y i → Bool} (nonempty : ∀ i, ∃ y, a i y = true)
    (incl : ∀ y : (∀ i, Y i), (∀ i, a i (y i) = true) → ∀ i, b i (y i) = true)
    (j : I) (z : Y j) (h : a j z = true) : b j z = true := by
  choose ys witness using nonempty
  let y := Function.update ys j z
  have matchA : ∀ i, a i (y i) = true := by
    intro i
    by_cases eq : i = j
    · subst i
      simpa [y] using h
    · simpa [y, Function.update_of_ne eq] using witness i
  simpa [y] using incl y matchA j

private lemma count_product {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] {n m : ℕ}
    (row : (∀ i, X i) ≃ Fin n) (col : (∀ i, Y i) ≃ Fin m)
    (factor : ∀ i, X i → Y i → Bool) (A : Fin n → Fin m → Bool)
    (agree : ∀ x y, A (row x) (col y) = true ↔ ∀ i, factor i (x i) (y i) = true) :
    (∏ i, (nonemptyProfiles (factor i)).card) ≤ (nonemptyProfiles A).card := by
  classical
  let P (i : I) := ↥(nonemptyProfiles (factor i))
  choose rep hr using fun i (p : P i) => (profile_data (factor i) p).1
  have positive (p : ∀ i, P i) (i : I) : ∃ y, (p i).val y = true :=
    (profile_data (factor i) (p i)).2
  let index (p : ∀ i, P i) := row (fun i => rep i (p i))
  have evaluate (p : ∀ i, P i) (y : ∀ i, Y i) :
      A (index p) (col y) = true ↔ ∀ i, (p i).val (y i) = true := by
    simpa [index, hr] using agree (fun i => rep i (p i)) y
  let image (p : ∀ i, P i) : ↥(nonemptyProfiles A) := ⟨A (index p), by
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    choose y hy using positive p
    intro empty
    have yes := (evaluate p y).2 hy
    simp [empty] at yes⟩
  have injective : Function.Injective image := by
    intro u v h
    have eq : A (index u) = A (index v) := congrArg Subtype.val h
    have iffAll (y : ∀ i, Y i) : (∀ i, (u i).val (y i) = true) ↔ ∀ i, (v i).val (y i) = true := by
      rw [←evaluate u y, ←evaluate v y, eq]
    funext i
    apply Subtype.ext
    funext z
    apply Bool.eq_iff_iff.mpr
    exact ⟨coordinate_true (positive u) (fun y => (iffAll y).mp) i z,
      coordinate_true (positive v) (fun y => (iffAll y).mpr) i z⟩
  simpa [P, Fintype.card_pi] using Fintype.card_le_of_injective image injective

/-- Each row and column tuple has a separate one-hot input wire. Products of
distinct nonempty factor profiles and each zero profile of the product give
a lower bound on the number of fan-in-two gates in any representation. -/
theorem tensor_profile_gate_bound {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] {n m : ℕ}
    (row : (∀ i, X i) ≃ Fin n) (col : (∀ i, Y i) ≃ Fin m)
    (factor : ∀ i, X i → Y i → Bool) (A : Fin n → Fin m → Bool)
    (tensor : ∀ x y, A (row x) (col y) = true ↔ ∀ i, factor i (x i) (y i) = true)
    (C : Circuit) (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (correct : Represents.Represents A C) :
    (∏ i, (nonemptyProfiles (factor i)).card) + (∏ i, (nonemptyProfiles (fun y x => factor i x y)).card) +
      zeroProfileCount A + zeroProfileCount (fun j i => A i j) ≤ C.size + 3 := by
  have rows := count_product row col factor A tensor
  have cols := count_product col row (fun i y x => factor i x y) (fun j i => A i j)
    (fun y x => tensor x y)
  have := count_profiles A
  have := count_profiles (fun j i => A i j)
  have := one_hot_reads A C fan correct
  omega

end PEqualNP.OneHotTensorProfiles
