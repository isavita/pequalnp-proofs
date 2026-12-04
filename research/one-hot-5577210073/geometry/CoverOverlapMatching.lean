import RankMatching
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open Submodule

/-- Number of covering rectangles that contain the specified cell. -/
def coverMultiplicity {I J : Type*} {k : Nat}
    (row : I → Fin k → Bool) (col : J → Fin k → Bool) (i : I) (j : J) : Nat :=
  (Finset.univ.filter fun e => row i e = true ∧ col j e = true).card

private theorem sum_rank_le {I J K : Type*} [Fintype I] [Fintype J] [Field K] (A B : Matrix I J K) :
    (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Submodule.mem_sup.mpr ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩,
    B.col j, Submodule.subset_span ⟨j,rfl⟩, rfl⟩

/-- A cover by fewer rectangles than the indicator rank must overlap along a matching of the deficit size. -/
theorem cover_overlap_matching {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {A : I → J → Bool} {k : Nat} (row : I → Fin k → Bool) (col : J → Fin k → Bool)
    (covers : ∀ i j, A i j = true ↔ ∃ e, row i e = true ∧ col j e = true) :
    ∃ (r : Fin ((Matrix.of fun i j => if A i j then (1:K) else 0).rank-k) ↪ I)
      (c : Fin ((Matrix.of fun i j => if A i j then (1:K) else 0).rank-k) ↪ J),
      ∀ i, 2 ≤ coverMultiplicity row col (r i) (c i) := by
  classical
  let B := Matrix.of fun i j => if A i j then (1:K) else 0
  let L : Matrix I (Fin k) K := Matrix.of fun i e => if row i e then 1 else 0
  let R : Matrix (Fin k) J K := Matrix.of fun e j => if col j e then 1 else 0
  have counts (i : I) (j : J) : (L * R) i j = (coverMultiplicity row col i j : K) := by
    change (∑ e, (if row i e then (1:K) else 0) * (if col j e then 1 else 0)) = _
    calc
      _ = ∑ e, if row i e = true ∧ col j e = true then (1:K) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        cases row i e <;> cases col j e <;> simp
      _ = _ := by simp [coverMultiplicity]
  have pos (i : I) (j : J) : 0 < coverMultiplicity row col i j ↔ A i j = true := by
    rw [covers,coverMultiplicity,Finset.card_pos]
    simp [Finset.Nonempty]
  let D := B - L*R
  have total := sum_rank_le (L*R) D
  have retract : L*R + D = B := by dsimp only [D]; abel
  rw [retract] at total
  have small := (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width : L.rank ≤ k)
  have deficit : B.rank-k ≤ D.rank := by omega
  obtain ⟨r,c,nonzero⟩ := exists_support_matching D
  let e := Fin.castLEEmb deficit
  refine ⟨e.trans r,e.trans c,?_⟩
  intro x
  let i := r (e x)
  let j := c (e x)
  change 2 ≤ coverMultiplicity row col i j
  by_contra h
  have nz : D i j ≠ 0 := nonzero (e x)
  have low : coverMultiplicity row col i j = 0 ∨ coverMultiplicity row col i j = 1 := by omega
  apply nz
  change B i j - (L*R) i j = 0
  rw [counts]
  rcases low with zero | one
  · have neg : A i j ≠ true := fun ha => by have t := (pos i j).mpr ha; omega
    simp [B,neg,zero]
  · have yes := (pos i j).mp (by omega)
    simp [B,yes,one]

#print axioms cover_overlap_matching
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
