import MatrixPrice

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

def indicator (K : Type*) [Zero K] [One K] (A : I → I → Bool) : Matrix I I K :=
  Matrix.of fun i j => if A i j then 1 else 0

def ones (I K : Type*) [One K] : Matrix I I K := Matrix.of fun _ _ => 1

/-- The constant-intersection Gram matrix gives an explicit right inverse. -/
theorem rank_of_gram (M : Matrix I I K) (k l : K)
    (hk : k ≠ 0) (hd : k-l ≠ 0)
    (gram : M * M.transpose = (k-l) • (1 : Matrix I I K) + l • ones I K)
    (rows : M * ones I K = k • ones I K) : M.rank = Fintype.card I := by
  let R := k • M.transpose - l • ones I K
  have h : M * R = (k*(k-l)) • (1 : Matrix I I K) := by
    dsimp only [R]
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,gram,rows,smul_add,smul_smul,smul_smul,smul_smul,mul_comm l k]
    exact add_sub_cancel_right ..
  have hinv : M * ((k*(k-l))⁻¹ • R) = 1 := by
    rw [Matrix.mul_smul,h,smul_smul,inv_mul_cancel₀ (mul_ne_zero hk hd),one_smul]
  have bound := Matrix.rank_mul_le_left M ((k*(k-l))⁻¹ • R)
  rw [hinv,Matrix.rank_one] at bound
  exact M.rank_le_card_height.antisymm bound

/-- In a square Boolean design, constant row size and constant inter-row overlap suffice. -/
theorem indicator_rank (A : I → I → Bool) (k l : Nat)
    (rows : ∀ i, (Finset.univ.filter fun j => A i j = true).card = k)
    (inter : ∀ i j, i ≠ j →
      (Finset.univ.filter fun c => A i c = true ∧ A j c = true).card = l)
    (hk : (k : K) ≠ 0) (hd : (k : K)-(l : K) ≠ 0) :
    (indicator K A).rank = Fintype.card I := by
  apply rank_of_gram _ (k:K) (l:K) hk hd
  · ext i j
    have dots : (indicator K A * (indicator K A).transpose) i j =
        (((Finset.univ.filter fun c => A i c = true ∧ A j c = true).card : Nat) : K) := by
      change (∑ c, (if A i c then (1:K) else 0)*(if A j c then 1 else 0)) = _
      calc
        _ = ∑ c, if A i c = true ∧ A j c = true then (1:K) else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          cases A i c <;> cases A j c <;> simp
        _ = _ := by simp
    rw [dots]
    by_cases eq : i=j
    · subst j
      simp [Matrix.add_apply,Matrix.smul_apply,ones,rows,smul_eq_mul]
    · simp [inter i j eq,Matrix.add_apply,Matrix.smul_apply,eq,ones,smul_eq_mul]
  · ext i j
    change (∑ c, (if A i c then (1:K) else 0)*1) = (k : K)*1
    simp [rows]

/-- The finite design realizes its full logarithmic rank price at every two-site placement. -/
theorem design_price {X : Type*} [PseudoMetricSpace X] [Nonempty I]
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) (A : I → I → Bool) (k l : Nat)
    (rows : ∀ i, (Finset.univ.filter fun j => A i j = true).card = k)
    (inter : ∀ i j, i ≠ j →
      (Finset.univ.filter fun c => A i c = true ∧ A j c = true).card = l)
    (hk : (k : K) ≠ 0) (hd : (k : K)-(l : K) ≠ 0) :
    P.price (tableTensor (indicator K A)) p = dist (p 0) (p 1) * Real.logb 2 (Fintype.card I) := by
  have rank := indicator_rank A k l rows inter hk hd
  rw [table_price_rank _ (rank ▸ Fintype.card_pos),rank]

#print axioms rank_of_gram
#print axioms indicator_rank
#print axioms design_price
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign
