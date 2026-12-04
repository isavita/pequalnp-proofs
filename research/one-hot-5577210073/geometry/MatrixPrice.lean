import DiagonalRestrictionPrices
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import Mathlib.LinearAlgebra.Matrix.Rank

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open SiteTensor
noncomputable section
open scoped Classical

variable {K : Type*} [Field K]

/-- The coefficient at the two sites is exactly the indicated entry, including
every zero and every nonzero entry of the matrix. -/
abbrev tableTensor {A : Type} [Fintype A] (M : Matrix A A K) : Raw.{0} (Fin 2) K :=
  ⟨fun _ => A, fun _ => inferInstance, fun x => M (x 0) (x 1)⟩

private theorem table_restrict {A B : Type} [Fintype A] [Fintype B]
    (M : Matrix A A K) (L : Matrix B A K) (R : Matrix A B K) :
    (tableTensor (L * M * R)).Restricts (tableTensor M) := by
  let _ : DecidableEq (Fin 2) := fun a b => Classical.propDecidable (a = b)
  let localMap : Fin 2 → B → A → K := fun i => if i = 0 then L else R.transpose
  refine ⟨localMap, fun x => ?_⟩
  change (L * M * R) (x 0) (x 1) =
    ∑ a : Fin 2 → A, M (a 0) (a 1) * ∏ i, localMap i (x i) (a i)
  rw [← (finTwoArrowEquiv A).symm.sum_comp]
  have left : localMap 0 = L := ite_eq_left rfl
  have one : (1 : Fin 2) ≠ 0 := fun h => (by decide : (1 : Nat) ≠ 0) (congrArg Fin.val h)
  have right : localMap 1 = R.transpose := ite_eq_right one
  simp only [Fintype.sum_prod_type, Fin.prod_univ_two, left, right, Matrix.transpose_apply,
    finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem one_tensor {A : Type} [Fintype A] [DecidableEq A] :
    (tableTensor (1 : Matrix A A K)).Equivalent (Raw.diagonal (Fin 2) K A) := by
  apply Raw.reindex_equivalent (fun _ => Equiv.refl A)
  intro (x : Fin 2 → A)
  change (1 : Matrix A A K) (x 0) (x 1) = (Raw.diagonal (Fin 2) K A).coeff x
  rw [Raw.diagonal_coeff_at (1 : Fin 2)]
  simp [Matrix.one_apply, Fin.forall_fin_two]

/-- Two displayed factorizations provide a certificate for the price of the
full coefficient matrix. The inner index is a shared alphabet of size r. -/
theorem table_price_of_factors {A : Type} [Fintype A] {r : Nat} (hr : 0 < r)
    (M : Matrix A A K) (U : Matrix A (Fin r) K) (V : Matrix (Fin r) A K)
    (L : Matrix (Fin r) A K) (R : Matrix A (Fin r) K)
    (fromShared : U * V = M) (toShared : L * M * R = 1)
    {X : Type*} [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor M) p = dist (p 0) (p 1) * Real.logb 2 r := by
  have up := table_restrict (1 : Matrix (Fin r) (Fin r) K) U V
  rw [Matrix.mul_one, fromShared] at up
  have down := table_restrict M L R
  rw [toShared] at down
  have both := one_tensor (K := K) (A := Fin r)
  have eq : (tableTensor M).Equivalent (Raw.diagonal (Fin 2) K (Fin r)) :=
    ⟨restrict_trans up both.1, restrict_trans both.2 down⟩
  have price := diagonal_price_exact P p (tableTensor M) hr eq
  have sites : Finset.univ.image (p : Fin 2 → X) = {p 0,p 1} := by simp [Finset.univ_fin2]
  rw [sites,P.diagonal_pair] at price
  exact price

private theorem selectBlocks {A : Type} [Fintype A] [DecidableEq A] {r s : Nat}
    (e : A ≃ Fin r ⊕ Fin s) :
    ∃ C : Matrix A (Fin r) K, C * C.transpose = (Matrix.fromBlocks 1 0 0 0).submatrix e e ∧
      C.transpose * C = 1 := by
  let C : Matrix A (Fin r) K := fun i j => if e i = Sum.inl j then 1 else 0
  refine ⟨C, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    change (∑ k : Fin r, (if e i = Sum.inl k then (1 : K) else 0) * (if e j = Sum.inl k then 1 else 0)) = (Matrix.fromBlocks 1 0 0 0) (e i) (e j)
    cases hi : e i with
    | inl a =>
      cases hj : e j with
      | inl b =>
        simp [Matrix.fromBlocks, Matrix.one_apply]
      | inr b => simp [Matrix.fromBlocks]
    | inr a =>
      cases hj : e j <;> simp [Matrix.fromBlocks]
  · apply Matrix.ext
    intro i j
    change (∑ k : A, (if e k = Sum.inl i then (1 : K) else 0) * (if e k = Sum.inl j then 1 else 0)) = (1 : Matrix (Fin r) (Fin r) K) i j
    have choose (x : A) (t : Fin r) : e x = Sum.inl t ↔ x = e.symm (Sum.inl t) :=
      e.eq_symm_apply.symm
    simp_rw [choose]
    simp [Matrix.one_apply, eq_comm]

/-- At two sites the spectral placement price of every positive-rank square
coefficient matrix is the site distance times the logarithm of its field rank. -/
theorem table_price_rank {A : Type} [Fintype A] (M : Matrix A A K) (positive : 0 < M.rank)
    {X : Type*} [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor M) p = dist (p 0) (p 1) * Real.logb 2 M.rank := by
  classical
  obtain ⟨B,D,e,⟨v,rfl⟩,⟨u,rfl⟩,normal⟩ := M.exists_rank_normal_form
  obtain ⟨C,spread,pick⟩ := selectBlocks (K := K) e
  have diagonal : (v : Matrix A A K) * M * (u : Matrix A A K) = C * C.transpose :=
    normal.trans spread.symm
  apply table_price_of_factors positive M ((↑v⁻¹ : Matrix A A K) * C) (C.transpose * (↑u⁻¹ : Matrix A A K))
    (C.transpose * (v : Matrix A A K)) ((u : Matrix A A K) * C) _ _ P p
  · calc
      _ = (↑v⁻¹ : Matrix A A K) * (C * C.transpose) * (↑u⁻¹ : Matrix A A K) := by
        simp only [Matrix.mul_assoc]
      _ = M := by rw [← diagonal]; simp [← Matrix.mul_assoc]
  · calc
      _ = C.transpose * ((v : Matrix A A K) * M * (u : Matrix A A K)) * C := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [diagonal]; simp [← Matrix.mul_assoc, pick]

#print axioms table_price_of_factors
#print axioms table_price_rank
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
