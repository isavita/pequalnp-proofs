import PEqualNP.Defs.MetaComplexity
import PEqualNP.Methods.DiagonalRestriction

/-! Tensor powers of the six-input desk table 4596679377998753786 under every
balanced bipartition. The lower-numbered bit on each side is its low bit. -/

namespace PEqualNP.Methods.BalancedSixInputCuts

open PEqualNP.DiagonalRestriction

/-- Each party supplies the bits in its own set in order of increasing index. -/
def assignment (left : Finset (Fin 6)) (x y : Fin 8) (i : Fin 6) : Bool :=
  if i ∈ left then x.val.testBit ((left.filter (· < i)).card)
  else y.val.testBit (((Finset.univ \ left).filter (· < i)).card)

/-- The original desk truth table with the two parties supplying the input. -/
def table (left : Finset (Fin 6)) (x y : Fin 8) : Bool :=
  (4596679377998753786 : ℕ).testBit (MetaComplexity.tableIndex (assignment left x y))

/-- The base of the tensor-power rank for a balanced split whose left side contains bit zero. -/
def rankBase (left : Finset (Fin 6)) : ℕ :=
  if left = {0, 1, 4} then 4 else if left = {0, 2, 5} ∨ left = {0, 4, 5} then 6 else 5

/-- The base of the tensor-power rectangle-cover number under the same convention. -/
def coverBase (left : Finset (Fin 6)) : ℕ := if left = {0, 4, 5} then 5 else 4

private def sites : Fin 10 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3},
    {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}]

private theorem exhaustive : ∀ left : Finset (Fin 6), left.card = 3 → 0 ∈ left →
    ∃ s : Fin 10, sites s = left := by decide +kernel

private structure Certificate (r c : ℕ) where
  pivotRow : Fin r → Fin 8
  pivotCol : Fin r → Fin 8
  inverse : Fin r → Fin r → ℤ
  mix : Fin 8 → Fin r → ℤ
  markedRow : Fin c → Fin 8
  markedCol : Fin c → Fin 8
  leftMask : Fin c → ℕ
  rightMask : Fin c → ℕ

private def rowMasks : Fin 10 → Fin 8 → ℕ := ![
  ![170, 255, 170, 255, 141, 175, 69, 119],
  ![10, 95, 138, 255, 221, 255, 85, 119],
  ![70, 223, 70, 255, 206, 223, 102, 119],
  ![230, 255, 102, 127, 196, 221, 100, 127],
  ![0, 255, 143, 175, 255, 255, 68, 119],
  ![204, 255, 3, 239, 204, 255, 103, 103],
  ![204, 255, 115, 127, 204, 255, 96, 110],
  ![12, 191, 51, 255, 140, 191, 119, 119],
  ![204, 255, 115, 127, 128, 187, 115, 127],
  ![60, 255, 124, 127, 48, 251, 120, 123]]

private def cells (s : Fin 10) (i j : Fin 8) : Bool :=
  (rowMasks s i).testBit j.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cellValues : ∀ s i j, cells s i j = table (sites s) i j := by decide +kernel

private def cert : (s : Fin 10) → Certificate (rankBase (sites s)) (coverBase (sites s))
  | 0 =>
    ⟨![0, 1, 4, 5, 6], ![0, 1, 3, 4, 6],
      ![![-1, 0, 0, 1, 0],
      ![0, 0, -1, 1, 0],
      ![1, 0, 1, -1, 0],
      ![-1, 1, 0, 0, -1],
      ![1, 0, 0, -1, 1]],
      ![![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1],
      ![-1, 1, -1, 1, 0]],
      ![0, 1, 4, 6], ![1, 4, 0, 6], ![202, 138, 47, 58], ![69, 119, 170, 141]⟩
  | 1 =>
    ⟨![0, 1, 2, 3, 4], ![0, 1, 3, 5, 7],
      ![![-1, 1, 0, 0, 0],
      ![-1, 1, 1, 0, -1],
      ![2, -1, -1, 0, 1],
      ![1, -1, -1, 1, 0],
      ![-1, 0, 1, 0, 0]],
      ![![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0],
      ![-1, 1, 0, 0, 0],
      ![-1, 1, 0, 1, -1]],
      ![0, 1, 2, 3], ![1, 0, 7, 5], ![250, 168, 47, 60], ![85, 119, 10, 136]⟩
  | 2 =>
    ⟨![0, 1, 3, 4], ![0, 1, 3, 5],
      ![![0, 1, 0, -1],
      ![1, 0, 0, 0],
      ![-1, 0, 0, 1],
      ![0, -1, 1, 0]],
      ![![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![1, 0, 0, 0],
      ![0, 0, 1, 0],
      ![0, 0, 0, 1],
      ![0, 1, 0, 0],
      ![1, -1, 1, 0],
      ![1, 0, 1, -1]],
      ![0, 1, 3, 4], ![1, 0, 5, 3], ![255, 58, 200, 170], ![70, 206, 102, 87]⟩
  | 3 =>
    ⟨![0, 1, 2, 4, 6], ![0, 1, 2, 5, 7],
      ![![-1, 1, 0, 0, 0],
      ![0, 0, 1, 0, -1],
      ![-1, 0, 1, 1, 0],
      ![1, 0, -1, -1, 1],
      ![1, 0, -1, 0, 0]],
      ![![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![-1, 1, 1, 0, 0],
      ![0, 0, 0, 1, 0],
      ![-1, 1, 0, 1, 0],
      ![0, 0, 0, 0, 1],
      ![-1, 1, 1, 0, 0]],
      ![0, 1, 4, 6], ![1, 0, 2, 5], ![143, 51, 207, 170], ![102, 196, 100, 93]⟩
  | 4 =>
    ⟨![1, 2, 3, 6, 7], ![0, 2, 3, 4, 5],
      ![![-1, 1, 0, -1, 1],
      ![0, 0, 0, 1, 0],
      ![1, 0, 0, 0, -1],
      ![1, 0, -1, 0, 0],
      ![0, -1, 1, 0, 0]],
      ![![0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1]],
      ![1, 2, 3, 6], ![4, 0, 5, 2], ![62, 242, 178, 58], ![143, 68, 119, 175]⟩
  | 5 =>
    ⟨![0, 1, 2, 3, 6], ![0, 2, 3, 4, 5],
      ![![0, 0, 1, 0, 0],
      ![1, 0, 0, -1, 1],
      ![0, 0, 0, 1, -1],
      ![0, 1, 0, -1, 0],
      ![-1, 0, -1, 1, 0]],
      ![![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0],
      ![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 1]],
      ![0, 1, 2, 3], ![2, 4, 0, 5], ![59, 34, 238, 234], ![204, 255, 3, 103]⟩
  | 6 =>
    ⟨![0, 1, 2, 3, 6, 7], ![0, 1, 2, 5, 6, 7],
      ![![0, 0, 0, 1, 0, -1],
      ![0, 0, 1, -1, -1, 1],
      ![0, 0, -1, 1, 0, 0],
      ![-1, 1, -1, 0, 1, 0],
      ![1, -1, 1, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0]],
      ![![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0],
      ![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1]],
      ![0, 1, 6, 7], ![2, 0, 5, 1], ![51, 46, 238, 170], ![204, 115, 96, 110]⟩
  | 7 =>
    ⟨![0, 1, 2, 3, 6], ![0, 2, 3, 6, 7],
      ![![0, 0, 1, 0, 0],
      ![0, 1, -1, -1, 1],
      ![1, -1, 1, 1, -1],
      ![0, -1, 0, 1, 0],
      ![-1, 1, -1, 0, 0]],
      ![![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0],
      ![0, 1, -1, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 1]],
      ![0, 1, 3, 4], ![2, 0, 6, 7], ![59, 238, 58, 200], ![12, 51, 140, 119]⟩
  | 8 =>
    ⟨![0, 1, 2, 3, 5], ![0, 2, 3, 6, 7],
      ![![-1, 1, 0, 0, 0],
      ![-1, 2, -1, 0, -1],
      ![1, -2, 0, 1, 1],
      ![1, -1, 1, 0, 0],
      ![0, 1, 0, -1, 0]],
      ![![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0],
      ![0, 1, 0, -1, 0],
      ![0, 0, 0, 0, 1],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0]],
      ![0, 2, 4, 5], ![2, 0, 7, 3], ![51, 139, 206, 34], ![128, 76, 115, 187]⟩
  | 9 =>
    ⟨![0, 1, 2, 3, 4, 5], ![0, 2, 3, 4, 6, 7],
      ![![0, 0, -1, 1, 0, 0],
      ![0, 1, 0, 0, 0, -1],
      ![1, -1, 0, 0, -1, 1],
      ![0, 0, 0, 0, 1, 0],
      ![-1, 0, 1, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0]],
      ![![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1],
      ![0, -1, 1, 0, 0, 1],
      ![0, -1, 0, 1, 0, 1]],
      ![0, 1, 2, 3, 4], ![2, 7, 6, 0, 4], ![15, 255, 34, 238, 170], ![60, 48, 251, 120, 123]⟩

private abbrev value (b : Bool) : ℤ := if b then 1 else 0

private abbrev Valid {r c : ℕ} (A : Fin 8 → Fin 8 → Bool) (d : Certificate r c) : Prop :=
  (∀ i j, value (A i j) = ∑ k, d.mix i k * value (A (d.pivotRow k) j)) ∧
  (∀ i j, (∑ k, value (A (d.pivotRow i) (d.pivotCol k)) * d.inverse k j) = if i = j then 1 else 0) ∧
  (∀ x y, A x y = true ↔ ∃ i, (d.leftMask i).testBit x.val = true ∧ (d.rightMask i).testBit y.val = true) ∧
  (∀ i, A (d.markedRow i) (d.markedCol i) = true) ∧
  (∀ i j, A (d.markedRow i) (d.markedCol j) = true → A (d.markedRow j) (d.markedCol i) = true → i = j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ s, Valid (cells s) (cert s) := by decide +kernel

private theorem rankOfCertificate (K : Type*) [Field K] {r c : ℕ} (A : Fin 8 → Fin 8 → Bool)
    (d : Certificate r c) (ok : Valid A d) : (incidenceMatrix K A).rank = r := by
  classical
  let M := incidenceMatrix K A
  let B := M.submatrix d.pivotRow id
  let L : Matrix (Fin 8) (Fin r) K := fun i j => (d.mix i j : K)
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

/-- For each balanced partition, oriented to put bit zero on the left, this gives
the exact incidence rank over every field and the minimum overlapping rectangle
cover for every number of independent copies. -/
theorem tensorPower_profile (K : Type*) [Field K] (left : Finset (Fin 6))
    (balanced : left.card = 3) (orientation : 0 ∈ left) (t : ℕ) :
    (incidenceMatrix K (tensorPowerTable (table left) t)).rank = rankBase left ^ t ∧
    HasRectangleCoverNumber (tensorPowerTable (table left) t) (coverBase left ^ t) := by
  obtain ⟨s, rfl⟩ := exhaustive left balanced orientation
  have he : cells s = table (sites s) := funext fun i => funext fun j => cellValues s i j
  rw [← he]
  let d := cert s
  have ok : Valid (cells s) d := checked s
  refine ⟨by rw [tensorPowerTable_rank, rankOfCertificate K (cells s) d ok], ?_⟩
  constructor
  · exact tensorPower_cover_upper (cells s) (fun i => {x : Fin 8 | (d.leftMask i).testBit x.val = true})
      (fun i => {y : Fin 8 | (d.rightMask i).testBit y.val = true}) ok.2.2.1 t
  · intro k l r cover
    exact tensorPower_foolingSet_cover_lower_bound (cells s) d.markedRow d.markedCol ok.2.2.2.1
      ok.2.2.2.2 t l r cover

end PEqualNP.Methods.BalancedSixInputCuts
