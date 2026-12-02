import PEqualNP.Methods.DiagonalRestriction
import PEqualNP.MetaComplexity.Helpers.RepReads

/-!
# Gate lower bounds for one-hot communication tables

Each input selects one row and one column. A fan-in-two circuit with g gates has
an output depending on at most g + 1 inputs. All unobserved rows give the same
response for each fixed column. The analogous statement holds for unobserved
columns. These two counts bound the incidence rank over any field.

For tensor powers, each tuple is a single label on its side. The proof uses
tensor-power rank together with the project's reachable-input theorem.
-/

namespace PEqualNP.DiagonalRestriction

open PEqualNP.CircuitLowerBounds

/-- Rows outside the observed set have a single common response, so there are
at most one more independent rows than observed labels. -/
theorem rank_le_observed_rows (K : Type*) [Field K] {α β : Type*} [Fintype β]
    (A : α → β → Bool) (observed : Finset α)
    (agree : ∀ x y, x ∉ observed → y ∉ observed → ∀ j, A x j = A y j) :
    (incidenceMatrix K A).rank ≤ observed.card + 1 := by
  classical
  let label (x : α) : Option ↥observed := if h : x ∈ observed then some ⟨x, h⟩ else none
  let rows : Matrix (Option ↥observed) β K := fun l j =>
    match l with
    | some x => incidenceMatrix K A x j
    | none => if h : ∃ x, x ∉ observed then incidenceMatrix K A h.choose j else 0
  have factors : incidenceMatrix K A = rows.submatrix label id := by
    ext x j
    by_cases hx : x ∈ observed
    · simp [Matrix.submatrix, rows, label, hx]
    · have absent : ∃ y, y ∉ observed := ⟨x, hx⟩
      simp [Matrix.submatrix, rows, label, hx, absent, incidenceMatrix, agree x _ hx absent.choose_spec j]
  calc
    (incidenceMatrix K A).rank = (rows.submatrix label id).rank := congrArg Matrix.rank factors
    _ ≤ rows.rank := rows.rank_submatrix_le label id
    _ ≤ Fintype.card (Option ↥observed) := Matrix.rank_le_card_height rows
    _ = observed.card + 1 := by simp

/-- On one active row and one active column, the incidence rank gives a size
bound for every circuit whose gates have at most two inputs. -/
theorem oneHot_circuit_rank_bound (K : Type*) [Field K] {n m : ℕ} (A : Fin n → Fin m → Bool)
    (C : Circuit) (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (correct : PEqualNP.Represents.Represents A C) :
    2 * (incidenceMatrix K A).rank ≤ C.size + 3 := by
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
    simp only [PEqualNP.MetaComplexity.RepReads.inp_getD, Finset.mem_insert, Finset.mem_singleton,
      equal a ha]
  have rows : (incidenceMatrix K A).rank ≤ L.card + 1 := by
    apply rank_le_observed_rows
    intro u v hu hv j
    have h1 : u.val ∉ S := by simpa [L] using hu
    have h2 : v.val ∉ S := by simpa [L] using hv
    apply same
    intro a ha
    have ne1 : a ≠ u.val := fun e => h1 (e ▸ ha)
    have ne2 : a ≠ v.val := fun e => h2 (e ▸ ha)
    simp [ne1, ne2]
  have cols : (incidenceMatrix K A).rank ≤ R.card + 1 := by
    rw [← Matrix.rank_transpose]
    change (incidenceMatrix K (fun j i => A i j)).rank ≤ R.card + 1
    apply rank_le_observed_rows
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
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hr
    have := i.isLt
    omega
  have total := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint split,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at total
  rw [Finset.card_singleton] at hcard
  change 2 * (incidenceMatrix K A).rank ≤ C.gates.length + 3
  omega

/-- Encode a tuple as a single one-hot label on each side of the communication table. -/
noncomputable def oneHotTensorTable {n m : ℕ} (A : Fin n → Fin m → Bool) (t : ℕ) :
    Fin (n ^ t) → Fin (m ^ t) → Bool :=
  let rows : (Fin t → Fin n) ≃ Fin (n ^ t) := Fintype.equivFinOfCardEq (by simp)
  let cols : (Fin t → Fin m) ≃ Fin (m ^ t) := Fintype.equivFinOfCardEq (by simp)
  fun i j => tensorPowerTable A t (rows.symm i) (cols.symm j)

theorem oneHotTensorTable_rank (K : Type*) [Field K] {n m : ℕ} (A : Fin n → Fin m → Bool) (t : ℕ) :
    (incidenceMatrix K (oneHotTensorTable A t)).rank = (incidenceMatrix K A).rank ^ t := by
  let rows : (Fin t → Fin n) ≃ Fin (n ^ t) := Fintype.equivFinOfCardEq (by simp)
  let cols : (Fin t → Fin m) ≃ Fin (m ^ t) := Fintype.equivFinOfCardEq (by simp)
  change (Matrix.reindex rows cols (incidenceMatrix K (tensorPowerTable A t))).rank = _
  rw [Matrix.rank_reindex, tensorPowerTable_rank]

theorem oneHotTensor_circuit_rank_bound (K : Type*) [Field K] {n m : ℕ} (A : Fin n → Fin m → Bool)
    (t : ℕ) (C : Circuit) (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (correct : PEqualNP.Represents.Represents (oneHotTensorTable A t) C) :
    2 * (incidenceMatrix K A).rank ^ t ≤ C.size + 3 := by
  rw [← oneHotTensorTable_rank K A t]
  exact oneHot_circuit_rank_bound K _ C fan correct

/-- Two independent copies of the desk table use 36 one-hot labels on each side. -/
theorem Table6661853679.twoCopy_circuit_lower_bound (C : Circuit)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (correct : PEqualNP.Represents.Represents (oneHotTensorTable Table6661853679.table 2) C) :
    69 ≤ C.size := by
  have result := oneHotTensor_circuit_rank_bound ℚ Table6661853679.table 2 C fan correct
  have base : (incidenceMatrix ℚ Table6661853679.table).rank = 6 := by
    simpa only [tensorPowerTable_rank, pow_one] using (Table6661853679.tensorPower_rank_and_cover ℚ 1).1
  rw [base] at result
  omega

end PEqualNP.DiagonalRestriction
