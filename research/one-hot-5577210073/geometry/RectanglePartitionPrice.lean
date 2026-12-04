import RectangleCoverPrices
import Mathlib.Data.Fintype.Option

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates

/-- A partition covers the true entries and covers each cell at most once. -/
def HasRectanglePartition {I J : Type*} (A : I → J → Bool) (k : Nat) : Prop :=
  ∃ (row : I → Fin k → Bool) (col : J → Fin k → Bool),
    (∀ i j, A i j = true ↔ ∃ e, row i e = true ∧ col j e = true) ∧
    ∀ i j a b, row i a = true → col j a = true → row i b = true → col j b = true → a = b

theorem HasRectanglePartition.cover {I J : Type*} {A : I → J → Bool} {k : Nat}
    (p : HasRectanglePartition A k) : HasRectangleCover A k := by
  obtain ⟨row,col,covered,_⟩ := p
  exact ⟨row,col,covered⟩

private theorem sum_cell {I J K : Type*} [Field K] {A : I → J → Bool} {k : Nat}
    {row : I → Fin k → Bool} {col : J → Fin k → Bool}
    (covered : ∀ i j, A i j = true ↔ ∃ e, row i e = true ∧ col j e = true)
    (unique : ∀ i j a b, row i a = true → col j a = true → row i b = true → col j b = true → a=b)
    (i : I) (j : J) (x : K) :
    (∑ e, (if row i e then x else 0) * (if col j e then (1:K) else 0)) =
      if A i j then x else 0 := by
  classical
  by_cases pos : A i j = true
  · obtain ⟨e,hr,hc⟩ := (covered i j).mp pos
    rw [Finset.sum_eq_single e]
    · simp [pos,hr,hc]
    · intro f _ ne
      by_cases r : row i f = true
      · have c : col j f ≠ true := fun h => ne (unique i j f e r h hr hc)
        simp [c]
      · simp [r]
    · simp
  · rw [ite_eq_right pos]
    apply Finset.sum_eq_zero
    intro e _
    by_cases r : row i e = true
    · have c : col j e ≠ true := fun h => pos ((covered i j).mpr ⟨e,r,h⟩)
      simp [c]
    · simp [r]

/-- The rank of the ones indicator is a lower bound for the number of
rectangles in a disjoint partition, over every field. -/
theorem partition_indicator_rank_le {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {A : I → J → Bool} {k : Nat} (p : HasRectanglePartition A k) :
    (indicatorMatrix K A true).rank ≤ k := by
  classical
  obtain ⟨row,col,covered,unique⟩ := p
  let L : Matrix I (Fin k) K := fun i e => if row i e then 1 else 0
  let R : Matrix (Fin k) J K := fun e j => if col j e then 1 else 0
  have eq : L * R = indicatorMatrix K A true := by
    ext i j
    exact sum_cell covered unique i j 1
  rw [←eq]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- A baseline scalar and the k rectangle indicators factor any two-scalar
encoding through k+1 dimensions. -/
theorem partition_scalar_rank_le {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {A : I → J → Bool} {k : Nat} (p : HasRectanglePartition A k) (code : Bool → K) :
    (Matrix.of fun i j => code (A i j)).rank ≤ k+1 := by
  classical
  obtain ⟨row,col,covered,unique⟩ := p
  let L : Matrix I (Option (Fin k)) K := fun i e =>
    match e with | none => code false | some a => if row i a then code true-code false else 0
  let R : Matrix (Option (Fin k)) J K := fun e j =>
    match e with | none => 1 | some a => if col j a then 1 else 0
  have eq : L * R = Matrix.of (fun i j => code (A i j)) := by
    ext i j
    change (∑ e : Option (Fin k), L i e * R e j) = code (A i j)
    rw [Fintype.sum_option]
    dsimp only [L,R]
    rw [sum_cell covered unique]
    cases h : A i j <;> simp
  rw [←eq]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- A positive-rank two-site encoding of a k-rectangle partition has price
at most the site distance times log₂(k+1). -/
theorem partition_price_le {I : Type} [Fintype I] {K X : Type*} [Field K] [PseudoMetricSpace X]
    {A : I → I → Bool} {k : Nat} (h : HasRectanglePartition A k) (code : Bool → K)
    (positive : 0 < (Matrix.of (fun i j => code (A i j))).rank)
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor (Matrix.of fun i j => code (A i j))) p ≤
      dist (p 0) (p 1) * Real.logb 2 (k+1) := by
  rw [table_price_rank _ positive]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast positive)
  exact_mod_cast partition_scalar_rank_le h code

#print axioms HasRectanglePartition.cover
#print axioms partition_indicator_rank_le
#print axioms partition_scalar_rank_le
#print axioms partition_price_le
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
