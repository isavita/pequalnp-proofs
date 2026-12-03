import PEqualNP.Library.TensorRectangleCertificate
import Mathlib.Algebra.CharP.Basic

namespace PEqualNP.TensorRectangleCertificate

private theorem map_incidence (K : Type*) [Field K] {X Y : Type*} (A : X → Y → Bool) :
    (incidence ℤ A).map (Int.castRingHom K) = incidence K A := by
  ext i j
  cases h : A i j <;> simp [incidence, Matrix.map_apply, h]

/-- An integer determinant and a codimension-one minor of determinant ±1
determine the incidence rank in every field. -/
theorem rank_of_unit_minor (K : Type*) [Field K] {n : ℕ}
    (A : Fin (n+1) → Fin (n+1) → Bool) (rows cols : Fin n → Fin (n+1)) (d : ℤ)
    (det : (incidence ℤ A).det = d)
    (minor : ((incidence ℤ A).submatrix rows cols).det = 1 ∨
      ((incidence ℤ A).submatrix rows cols).det = -1) :
    (incidence K A).rank = if (ringChar K : ℤ) ∣ d then n else n+1 := by
  let M := incidence K A
  have fullDet : M.det = (d : K) := by
    calc
      M.det = ((incidence ℤ A).map (Int.castRingHom K)).det := congrArg Matrix.det (map_incidence K A).symm
      _ = (Int.castRingHom K) (incidence ℤ A).det := ((Int.castRingHom K).map_det _).symm
      _ = (d : K) := by rw [det]; rfl
  have hm : (M.submatrix rows cols).det ≠ 0 := by
    have eq : (M.submatrix rows cols).det =
        (((incidence ℤ A).submatrix rows cols).det : K) := by
      rw [show M = (incidence ℤ A).map (Int.castRingHom K) from (map_incidence K A).symm]
      exact
        ((Int.castRingHom K).map_det_submatrix (incidence ℤ A) rows cols).symm
    rw [eq]
    rcases minor with h | h <;> simp [h]
  have lower : n ≤ M.rank := by
    have e := Matrix.rank_of_det_ne_zero hm
    have le := M.rank_submatrix_le rows cols
    rwa [e, Fintype.card_fin] at le
  change M.rank = _
  split
  · rename_i divides
    have dz : M.det = 0 := fullDet.trans ((CharP.intCast_eq_zero_iff K (ringChar K) d).mpr divides)
    have off : M.rank ≠ n+1 := by
      intro eq
      have onto := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (show M.rank = Fintype.card (Fin (n+1)) by simpa using eq)
      exact (M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp onto)).ne_zero dz
    have cap := M.rank_le_card_width
    rw [Fintype.card_fin] at cap
    omega
  · rename_i no
    have nz : M.det ≠ 0 := fun h => no ((CharP.intCast_eq_zero_iff K (ringChar K) d).mp (fullDet.symm.trans h))
    simpa using Matrix.rank_of_det_ne_zero nz

/-- For independent square Boolean tables with a unimodular minor of
codimension one in each factor, the field characteristic and the integer
determinants give the rank of the entire product. -/
theorem product_rank_of_unit_minors (K : Type*) [Field K] {I : Type*} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (A : ∀ i, Fin (n i+1) → Fin (n i+1) → Bool)
    (rows cols : ∀ i, Fin (n i) → Fin (n i+1)) (d : I → ℤ)
    (det : ∀ i, (incidence ℤ (A i)).det = d i)
    (minor : ∀ i, ((incidence ℤ (A i)).submatrix (rows i) (cols i)).det = 1 ∨
      ((incidence ℤ (A i)).submatrix (rows i) (cols i)).det = -1) :
    (incidence K (tableProduct A)).rank =
      ∏ i, if (ringChar K : ℤ) ∣ d i then n i else n i+1 := by
  rw [(tensorProduct_certificates K A).1]
  exact Finset.prod_congr rfl fun i _ => rank_of_unit_minor K (A i) (rows i) (cols i) (d i) (det i) (minor i)

#print axioms rank_of_unit_minor
#print axioms product_rank_of_unit_minors

end PEqualNP.TensorRectangleCertificate
