import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open Module Submodule

private theorem independent_selection {I K V : Type*} [Finite I] [Field K] [AddCommGroup V]
    [Module K V] (v : I → V) :
    ∃ f : Fin (finrank K (span K (Set.range v))) → I, LinearIndependent K (v ∘ f) := by
  classical
  obtain ⟨s,_,_,covers,ind⟩ := exists_linearIndepOn_extension (K:=K) (v:=v)
    (s:=∅) (t:=Set.univ) (by simp) (by simp)
  let : Fintype s := Fintype.ofFinite s
  have ran : Set.range (fun i : s => v i) = v '' s := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have spanning : span K (Set.range (fun i : s => v i)) = span K (Set.range v) := by
    rw [ran]
    exact le_antisymm (span_mono (Set.image_subset_range ..))
      (span_le.mpr (by simpa using covers))
  have size : Fintype.card s = finrank K (span K (Set.range v)) := by
    rw [← spanning]
    exact (finrank_span_eq_card ind).symm
  let e : s ≃ Fin (finrank K (span K (Set.range v))) := Fintype.equivFinOfCardEq size
  exact ⟨fun i => e.symm i, ind.comp e.symm e.symm.injective⟩

/-- A finite matrix has a nonsingular square selection of size equal to its rank. -/
theorem exists_nonzero_minor {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    (A : Matrix I J K) :
    ∃ (row : Fin A.rank → I) (col : Fin A.rank → J), (A.submatrix row col).det ≠ 0 := by
  classical
  have cols : ∃ col : Fin A.rank → J, LinearIndependent K (A.col ∘ col) := by
    rw [A.rank_eq_finrank_span_cols]
    exact independent_selection A.col
  obtain ⟨col,ind⟩ := cols
  let B : Matrix I (Fin A.rank) K := A.submatrix id col
  have bcols : LinearIndependent K B.col := ind
  have size : B.rank = A.rank := by
    rw [B.rank_eq_finrank_span_cols,finrank_span_eq_card bcols,Fintype.card_fin]
  have rows : ∃ row : Fin A.rank → I, LinearIndependent K (B.row ∘ row) := by
    have dim : finrank K (span K (Set.range B.row)) = A.rank :=
      B.rank_eq_finrank_span_row.symm.trans size
    obtain ⟨f,indRows⟩ := independent_selection (K:=K) B.row
    let e := finCongr dim.symm
    exact ⟨f ∘ e, indRows.comp e e.injective⟩
  obtain ⟨row,h⟩ := rows
  exact ⟨row,col,Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_row h)⟩

/-- Reducing an integer matrix into any field cannot increase its rational
rank. A nonsingular minor in that field lifts to a nonzero integer determinant. -/
theorem integer_matrix_rank_le_rational {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (K : Type*) [Field K] :
    (A.map (Int.castRingHom K)).rank ≤ (A.map (Int.castRingHom ℚ)).rank := by
  classical
  let B := A.map (Int.castRingHom K)
  obtain ⟨row,col,minor⟩ := exists_nonzero_minor B
  let N := A.submatrix row col
  have survives : (Int.castRingHom K) N.det ≠ 0 := by
    rw [RingHom.map_det]
    exact minor
  have integer : N.det ≠ 0 := fun zero => survives (by simp [zero])
  have rational : (N.map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix N).det ≠ 0
    rw [← RingHom.map_det]
    change (N.det : ℚ) ≠ 0
    exact_mod_cast integer
  have rank := (N.map (Int.castRingHom ℚ)).rank_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr rational))
  rw [Fintype.card_fin] at rank
  exact rank ▸ (A.map (Int.castRingHom ℚ)).rank_submatrix_le row col

private theorem minor_le_rank {I J F : Type*} [Fintype J] [Field F] (B : Matrix I J F)
    {n : Nat} (row : Fin n → I) (col : Fin n → J) (h : (B.submatrix row col).det ≠ 0) :
    n ≤ B.rank := by
  have bound := Matrix.rank_submatrix_le B row col
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at bound

/-- Changing the coefficient field through a field homomorphism preserves matrix rank. -/
theorem field_extension_rank {I J K L : Type*} [Fintype I] [Fintype J] [Field K] [Field L]
    (f : K →+* L) (A : Matrix I J K) : (A.map f).rank = A.rank := by
  classical
  have det_iff {n : Nat} (row : Fin n → I) (col : Fin n → J) :
      ((A.map f).submatrix row col).det ≠ 0 ↔ (A.submatrix row col).det ≠ 0 := by
    change (f.mapMatrix (A.submatrix row col)).det ≠ 0 ↔ _
    rw [← RingHom.map_det]
    simp
  apply le_antisymm
  · obtain ⟨row,col,h⟩ := exists_nonzero_minor (A.map f)
    exact minor_le_rank A row col ((det_iff row col).mp h)
  · obtain ⟨row,col,h⟩ := exists_nonzero_minor A
    exact minor_le_rank (A.map f) row col ((det_iff row col).mpr h)

#print axioms exists_nonzero_minor
#print axioms field_extension_rank
#print axioms integer_matrix_rank_le_rational
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
