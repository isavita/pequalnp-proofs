import CoverOverlapMatching
import PlaneFivePrice

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign.PlaneFive

/-- A cover of the nonincidences by k rectangles has a matching of at least 31-k overlaps. -/
theorem nonincidence_overlap_matching {k : Nat} (row col : Fin 31 → Fin k → Bool)
    (cover : ∀ i j, nonincidence i j = true ↔ ∃ e, row i e = true ∧ col j e = true) :
    ∃ (r c : Fin (31-k) ↪ Fin 31), ∀ i, 2 ≤ coverMultiplicity row col (r i) (c i) := by
  have rank : (Matrix.of fun i j => if nonincidence i j then (1:ℚ) else 0).rank = 31 :=
    nonincidence_rank ℚ (by norm_num)
  let result (n : Nat) : Prop := ∃ (r c : Fin (n-k) ↪ Fin 31),
    ∀ i, 2 ≤ coverMultiplicity row col (r i) (c i)
  apply (congrArg result rank).mp
  exact cover_overlap_matching (K:=ℚ) row col cover

/-- The least size of a disjoint rectangle partition of the zero entries of the desk matrix is exactly 31. -/
theorem nonincidence_partition_exact :
    (∃ row col : Fin 31 → Fin 31 → Bool,
      (∀ i j, nonincidence i j = true ↔ ∃ e, row i e = true ∧ col j e = true) ∧
      ∀ i j, coverMultiplicity row col i j ≤ 1) ∧
    (∀ {k : Nat} (row col : Fin 31 → Fin k → Bool),
      (∀ i j, nonincidence i j = true ↔ ∃ e, row i e = true ∧ col j e = true) →
      (∀ i j, coverMultiplicity row col i j ≤ 1) → 31 ≤ k) := by
  constructor
  · refine ⟨fun i e => decide (e=i),fun j e => nonincidence e j,?_,?_⟩
    · intro i j
      simp
    · intro i j
      simp only [coverMultiplicity,decide_eq_true_eq]
      apply le_trans (Finset.card_le_card (t := {i}) ?_) (by simp)
      intro e he
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2.1
  · intro k row col cover unique
    by_contra h
    obtain ⟨r,c,overlap⟩ := nonincidence_overlap_matching row col cover
    let x : Fin (31-k) := ⟨0,by omega⟩
    have more := overlap x
    have less := unique (r x) (c x)
    omega

#print axioms nonincidence_overlap_matching
#print axioms nonincidence_partition_exact
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign.PlaneFive
