import PEqualNP.Methods.DiagonalRestriction

namespace PEqualNP.Methods.MatrixTensorCertificate

open PEqualNP.DiagonalRestriction

/-- Rows and columns of an invertible minor, integer row reconstructions,
and paired upper and lower rectangle witnesses. -/
structure Certificate (m n r c : ℕ) where
  pivotRow : Fin r → Fin m
  pivotCol : Fin r → Fin n
  inverse : Fin r → Fin r → ℤ
  mix : Fin m → Fin r → ℤ
  markedRow : Fin c → Fin m
  markedCol : Fin c → Fin n
  leftMask : Fin c → ℕ
  rightMask : Fin c → ℕ

private abbrev value (b : Bool) : ℤ := if b then 1 else 0

abbrev Valid {m n r c : ℕ} (A : Fin m → Fin n → Bool) (d : Certificate m n r c) : Prop :=
  (∀ i j, value (A i j) = ∑ k, d.mix i k * value (A (d.pivotRow k) j)) ∧
  (∀ i j, (∑ k, value (A (d.pivotRow i) (d.pivotCol k)) * d.inverse k j) = if i = j then 1 else 0) ∧
  (∀ x y, A x y = true ↔ ∃ i, (d.leftMask i).testBit x.val = true ∧ (d.rightMask i).testBit y.val = true) ∧
  (∀ i, A (d.markedRow i) (d.markedCol i) = true) ∧
  (∀ i j, A (d.markedRow i) (d.markedCol j) = true → A (d.markedRow j) (d.markedCol i) = true → i = j)

/-- A certified integer inverse and row reconstruction work in every characteristic. -/
theorem rankOfCertificate (K : Type*) [Field K] {m n r c : ℕ} (A : Fin m → Fin n → Bool)
    (d : Certificate m n r c) (ok : Valid A d) : (incidenceMatrix K A).rank = r := by
  classical
  let M := incidenceMatrix K A
  let B := M.submatrix d.pivotRow id
  let L : Matrix (Fin m) (Fin r) K := fun i j => (d.mix i j : K)
  have generates : M = L * B := by
    ext i j
    have h := congrArg (fun z : ℤ => (z : K)) (ok.1 i j)
    change (if A i j then (1 : K) else 0) = ∑ k, (d.mix i k : K) * (if A (d.pivotRow k) j then 1 else 0)
    simpa [value, mul_ite] using h
  let S := M.submatrix d.pivotRow d.pivotCol
  let inv : Matrix (Fin r) (Fin r) K := fun i j => (d.inverse i j : K)
  have cancels : S * inv = 1 := by
    ext i j
    have h := congrArg (fun z : ℤ => (z : K)) (ok.2.1 i j)
    change (∑ k, (if A (d.pivotRow i) (d.pivotCol k) then (1 : K) else 0) *
      (d.inverse k j : K)) = if i = j then 1 else 0
    simpa [value, ite_mul] using h
  apply Nat.le_antisymm
  · calc
      M.rank = (L * B).rank := congrArg Matrix.rank generates
      _ ≤ L.rank := Matrix.rank_mul_le_left _ _
      _ ≤ r := by simpa using Matrix.rank_le_card_width L
  · calc
      r = (1 : Matrix (Fin r) (Fin r) K).rank := by simp
      _ = (S * inv).rank := congrArg Matrix.rank cancels.symm
      _ ≤ S.rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_submatrix_le M d.pivotRow d.pivotCol

/-- A verified integer rank certificate, rectangle cover and fooling set give
both exact invariants for every tensor power over every field. -/
theorem tensorPower_profile (K : Type*) [Field K] {m n r c : ℕ} (A : Fin m → Fin n → Bool)
    (d : Certificate m n r c) (ok : Valid A d) (t : ℕ) :
    (incidenceMatrix K (tensorPowerTable A t)).rank = r ^ t ∧
      HasRectangleCoverNumber (tensorPowerTable A t) (c ^ t) := by
  refine ⟨by rw [tensorPowerTable_rank, rankOfCertificate K A d ok], ?_⟩
  constructor
  · exact tensorPower_cover_upper A (fun i => {x : Fin m | (d.leftMask i).testBit x.val = true})
      (fun i => {y : Fin n | (d.rightMask i).testBit y.val = true}) ok.2.2.1 t
  · intro k l r cover
    exact tensorPower_foolingSet_cover_lower_bound A d.markedRow d.markedCol ok.2.2.2.1
      ok.2.2.2.2 t l r cover

end PEqualNP.Methods.MatrixTensorCertificate
