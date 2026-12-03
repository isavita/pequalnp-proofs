import PEqualNP.Library.FractionalRectangleProduct
import PEqualNP.MetaComplexity.Helpers.RepReads

/-!
# Fractional rectangle packing as a gate lower bound

Each tuple of row indices has its own input wire. Each tuple of column indices
also has its own input wire. The accepted input promise selects one wire on
each side. The coordinate tables, alphabets, and enumerations may differ.
-/

namespace PEqualNP.TensorRectangleCertificate

open PEqualNP.CircuitLowerBounds
open scoped BigOperators

private lemma cover_by_observed {X Y : Type*} [DecidableEq X] (A : X → Y → Bool)
    (seen : Finset X) (agree : ∀ x z, x ∉ seen → z ∉ seen → ∀ y, A x y = A z y) :
    ∃ (L : Fin (seen.card+1) → Set X) (R : Fin (seen.card+1) → Set Y), Covers A L R := by
  classical
  let tag (x : X) : Option ↥seen := if h : x ∈ seen then some ⟨x,h⟩ else none
  let index : Option ↥seen ≃ Fin (seen.card+1) := Fintype.equivFinOfCardEq (by simp)
  have same {x z : X} (e : tag x = tag z) (y : Y) : A x y = A z y := by
    by_cases hx : x ∈ seen <;> by_cases hz : z ∈ seen
    · have eq : x = z := by simpa [tag,hx,hz] using e
      rw [eq]
    · simp [tag,hx,hz] at e
    · simp [tag,hx,hz] at e
    · exact agree _ _ hx hz _
  refine ⟨fun j => {x | index (tag x) = j},
    fun j => {y | ∃ z, index (tag z) = j ∧ A z y = true}, ?_⟩
  intro x y
  constructor
  · intro h
    exact ⟨index (tag x), rfl, x, rfl, h⟩
  · rintro ⟨j,hx,z,hz,yes⟩
    exact (same (index.injective (hx.trans hz.symm)) y).trans yes

private def emptyMultiCover {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : X → Y → Bool) : MultiCover A 0 0 where
  left := Fin.elim0
  right := Fin.elim0
  inside := fun c => Fin.elim0 c
  often := fun _ _ _ => Nat.zero_le _

/-- Give each factor `d i` marked accepted cells, with multiplicity, so that
no accepting rectangle contains more than `b i` of them. Any fan-in-two
circuit representing the product in one-hot row and column encoding obeys
the gate bound below. An encoding is any bijection of tuple labels with wires. -/
theorem oneHot_product_packing_gate_bound {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    {n m : ℕ} (rowLabels : (∀ i, X i) ≃ Fin n) (colLabels : (∀ i, Y i) ≃ Fin m)
    (factors : ∀ i, X i → Y i → Bool) (d b : I → ℕ) (pack : ∀ i, RectanglePacking (factors i) (d i) (b i))
    (C : Circuit) (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (correct : PEqualNP.Represents.Represents (fun i j => tableProduct factors (rowLabels.symm i) (colLabels.symm j)) C) :
    2 * (∏ i, d i) ≤ (C.size+3) * ∏ i, b i := by
  classical
  let A (i : Fin n) (j : Fin m) := tableProduct factors (rowLabels.symm i) (colLabels.symm j)
  change PEqualNP.Represents.Represents A C at correct
  have lower (k : ℕ) (P : Fin k → Set (Fin n)) (Q : Fin k → Set (Fin m)) (cov : Covers A P Q) :
      (∏ i, d i) ≤ k * ∏ i, b i := by
    apply (fractionalProduct_bounds factors d b (fun _ => 0) (fun _ => 0) pack
      (fun i => emptyMultiCover (factors i))).1 k (fun j => rowLabels ⁻¹' P j) (fun j => colLabels ⁻¹' Q j)
    intro x y
    simpa [A] using cov (rowLabels x) (colLabels y)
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
  obtain ⟨P,Q,rowsCover⟩ := cover_by_observed A L rows
  obtain ⟨U,V,colsCover⟩ := cover_by_observed (fun j i => A i j) R cols
  have rowCost := lower _ P Q rowsCover
  have colCost := lower _ V U (fun i j => by simpa only [and_comm] using colsCover j i)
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
  calc
    2 * (∏ i, d i) = (∏ i, d i) + ∏ i, d i := two_mul _
    _ ≤ (L.card+1)*(∏ i, b i) + (R.card+1)*(∏ i, b i) := Nat.add_le_add rowCost colCost
    _ = ((L.card+1) + (R.card+1))*(∏ i, b i) := (Nat.add_mul _ _ _).symm
    _ ≤ (C.size+3)*(∏ i, b i) := Nat.mul_le_mul_right _ (by change _ ≤ C.gates.length+3; omega)

end PEqualNP.TensorRectangleCertificate
