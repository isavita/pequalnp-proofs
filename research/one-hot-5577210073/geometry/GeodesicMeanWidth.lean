import DiagonalRestrictionPrices
import OAI.LinearAlgebra.SpectralBooks.TriangleWidth

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open scoped Classical RealInnerProductSpace

noncomputable section

private theorem image_option {X : Type*} (S : Finset X) (a : X) :
    Finset.univ.image (fun z : Option (Fin S.card) => z.elim a (fun i => (S.equivFin.symm i).val))
      = insert a S := by
  ext b
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    cases i with
    | none => exact Finset.mem_insert_self _ _
    | some i => exact Finset.mem_insert_of_mem (S.equivFin.symm i).property
  · intro h
    rcases Finset.mem_insert.mp h with rfl | inside
    · exact Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩
    · refine Finset.mem_image.mpr ⟨some (S.equivFin ⟨b,inside⟩), Finset.mem_univ _, ?_⟩
      simp

/-- Adding a new recipient costs at most the distance to any recipient already present. -/
theorem diagonal_insert_le {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) {S : Finset X} {x : X} (hx : x ∈ S) (y : X) :
    P.diagonal (insert y S) ≤ P.diagonal S + dist x y := by
  let place (a : X) (z : Option (Fin S.card)) := z.elim a (fun i => (S.equivFin.symm i).val)
  have bound := P.diagonal_transport (place x) (place y)
  have costs : ∑ z, dist (place x z) (place y z) = dist x y := by
    rw [Fintype.sum_option]
    simp [place]
  rw [costs, show Finset.univ.image (place x) = insert x S from image_option S x,
    show Finset.univ.image (place y) = insert y S from image_option S y,
    Finset.insert_eq_of_mem hx, Real.dist_eq, abs_sub_le_iff] at bound
  linarith [bound.2]

/-- The shared-bit price on every finite nonempty subset of an isometric real
line is its span, including when the ambient spectral space contains other sites. -/
theorem diagonal_line_span {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (e : ℝ → X) (he : Isometry e)
    (S : Finset ℝ) (hS : S.Nonempty) :
    P.diagonal (S.image e) = S.max' hS - S.min' hS := by
  classical
  have upper (U : Finset ℝ) (hU : U.Nonempty) :
      P.diagonal (U.image e) ≤ U.max' hU - U.min' hU := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      let a := U.min' hU
      let b := U.max' hU
      have ha : a ∈ U := U.min'_mem hU
      have hb : b ∈ U := U.max'_mem hU
      by_cases same : a = b
      · have single : U = {a} := by
          ext z
          simp only [Finset.mem_singleton]
          refine ⟨fun hz => le_antisymm ?_ (U.min'_le z hz),fun hz => hz ▸ ha⟩
          exact (U.le_max' z hz).trans same.ge
        change P.diagonal (U.image e) ≤ b - a
        rw [single, Finset.image_singleton, P.diagonal_singleton, same, sub_self]
      · let V := U.erase b
        have hav : a ∈ V := Finset.mem_erase.mpr ⟨same,ha⟩
        have hv : V.Nonempty := ⟨a,hav⟩
        let c := V.max' hv
        have hc : c ∈ V := V.max'_mem hv
        have step := diagonal_insert_le P (Finset.mem_image_of_mem e hc) (e b)
        have restored : insert (e b) (V.image e) = U.image e := by
          rw [← Finset.image_insert, Finset.insert_erase hb]
        have cb : c ≤ b := U.le_max' _ (Finset.mem_of_mem_erase hc)
        have lower : a ≤ V.min' hv := U.min'_le _ (Finset.mem_of_mem_erase (V.min'_mem hv))
        have rest := ih V (Finset.erase_ssubset hb) hv
        rw [restored, he.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr cb)] at step
        change P.diagonal (U.image e) ≤ b - a
        change P.diagonal (V.image e) ≤ c - V.min' hv at rest
        linarith
  apply le_antisymm (upper S hS)
  let p (i : Fin S.card) := e (S.equivFin.symm i).val
  let i := S.equivFin ⟨S.min' hS,S.min'_mem hS⟩
  let j := S.equivFin ⟨S.max' hS,S.max'_mem hS⟩
  have : Nonempty (Fin S.card) := ⟨i⟩
  have bound := P.dist_le_diagonal p i j
  have image : Finset.univ.image p = S.image e := by
    ext x
    constructor
    · rintro hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem e (S.equivFin.symm k).property
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨S.equivFin ⟨y,hy⟩,Finset.mem_univ _,by simp [p]⟩
  rw [P.price_binaryDiagonal_eq, image] at bound
  simpa [p,i,j,he.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (S.min'_le _ (S.max'_mem hS)))] using bound

/-- For real sites the two extreme projections determine the entire support
function, so the normalized Gaussian mean width is the length of their span. -/
theorem meanWidth_real_span (S : Finset ℝ) (hS : S.Nonempty) :
    meanWidth S hS = S.max' hS - S.min' hS := by
  classical
  let a := S.min' hS
  let b := S.max' hS
  have ha : a ∈ S := S.min'_mem hS
  have hb : b ∈ S := S.max'_mem hS
  have hf : support S hS = support {a,b} (Finset.insert_nonempty _ _) := by
    funext u
    simp only [support,Finset.sup'_insert (Finset.singleton_nonempty b),Finset.sup'_singleton]
    apply le_antisymm
    · apply Finset.sup'_le
      intro z hz
      change z * u ≤ max (a * u) (b * u)
      by_cases hu : 0 ≤ u
      · exact (mul_le_mul_of_nonneg_right (S.le_max' _ hz) hu).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right (S.min'_le _ hz) (le_of_not_ge hu)).trans (le_max_left _ _)
    · exact max_le (Finset.le_sup' _ ha) (Finset.le_sup' _ hb)
  calc
    meanWidth S hS = meanWidth {a,b} (Finset.insert_nonempty _ _) := by unfold meanWidth; rw [hf]
    _ = dist a b := meanWidth_pair a b
    _ = b - a := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (S.min'_le _ hb))]; ring

theorem diagonal_line_meanWidth {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (e : ℝ → X) (he : Isometry e)
    (S : Finset ℝ) (hS : S.Nonempty) :
    P.diagonal (S.image e) = meanWidth S hS :=
  (diagonal_line_span P e he S hS).trans (meanWidth_real_span S hS).symm

#print axioms diagonal_insert_le
#print axioms diagonal_line_span
#print axioms meanWidth_real_span
#print axioms diagonal_line_meanWidth
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
