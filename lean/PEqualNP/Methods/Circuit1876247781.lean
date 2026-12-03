import PEqualNP.Library.TensorRectangleCertificate
import Mathlib.Data.Fin.VecNotation

namespace PEqualNP.Methods.Circuit1876247781

open PEqualNP.TensorRectangleCertificate
open scoped BigOperators

/-- `false` selects the desk table and `true` selects the complementary table. -/
def table (negated : Bool) (r c : Fin 6) : Bool :=
  Bool.xor ((1876247781 : ℕ).testBit (6 * r.val + c.val)) negated

def rankBase (negated : Bool) : ℕ := if negated then 5 else 6
def coverBase (negated : Bool) : ℕ := if negated then 4 else 5

private structure RankCertificate (r : ℕ) where
  row : Fin r → Fin 6
  col : Fin r → Fin 6
  inverse : Fin r → Fin r → ℤ
  mix : Fin 6 → Fin r → ℤ

private def ranks : (b : Bool) → RankCertificate (rankBase b)
  | false => ⟨![0, 1, 2, 3, 4, 5],
      ![0, 1, 2, 3, 4, 5],
      ![![0, 0, 0, 0, 0, 1], ![1, 1, 0, -1, 0, -1], ![1, 0, 1, -1, 0, 0], ![-2, -1, 0, 1, 1, 1], ![-1, 0, 0, 1, 0, 0], ![0, 0, -1, 1, 0, -1]],
      ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]⟩
  | true => ⟨![0, 1, 2, 3, 5],
      ![0, 1, 2, 3, 4],
      ![![0, 0, 1, -1, 0], ![-1, -1, 0, 1, 1], ![-1, 0, 0, 0, 1], ![1, 1, 0, 0, -1], ![1, 0, 0, -1, 0]],
      ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![1, 0, 0, -1, 0], ![0, 0, 0, 0, 1]]⟩

private abbrev value (b : Bool) : ℤ := if b then 1 else 0

private lemma rankWitness (b : Bool) :
    (∀ i j, value (table b i j) =
      ∑ k, (ranks b).mix i k * value (table b ((ranks b).row k) j)) ∧
    (∀ i j, (∑ k, value (table b ((ranks b).row i) ((ranks b).col k)) * (ranks b).inverse k j) =
      if i = j then 1 else 0) := by
  cases b <;> decide +kernel

private lemma single_rank (K : Type*) [Field K] (b : Bool) :
    (incidence K (table b)).rank = rankBase b := by
  classical
  let M := incidence K (table b)
  let r := rankBase b
  let d := ranks b
  let B := M.submatrix d.row id
  let L : Matrix (Fin 6) (Fin r) K := fun i j => (d.mix i j : K)
  have generates : M = L * B := by
    ext i j
    have h := congrArg (fun z : ℤ => (z : K)) ((rankWitness b).1 i j)
    change (if table b i j then (1 : K) else 0) =
      ∑ k, ((ranks b).mix i k : K) * (if table b ((ranks b).row k) j then 1 else 0)
    simpa [value, mul_ite] using h
  let S := M.submatrix d.row d.col
  let inv : Matrix (Fin r) (Fin r) K := fun i j => (d.inverse i j : K)
  have cancels : S * inv = 1 := by
    ext i j
    have h := congrArg (fun z : ℤ => (z : K)) ((rankWitness b).2 i j)
    change (∑ k, (if table b ((ranks b).row i) ((ranks b).col k) then (1 : K) else 0) *
      ((ranks b).inverse k j : K)) = if i = j then 1 else 0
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
      _ ≤ M.rank := Matrix.rank_submatrix_le M d.row d.col

private structure Rectangles (c : ℕ) where
  left : Fin c → ℕ
  right : Fin c → ℕ
  row : Fin c → Fin 6
  col : Fin c → Fin 6

private def rectangles : (b : Bool) → Rectangles (coverBase b)
  | false => ⟨![2, 12, 16, 25, 59], ![19, 20, 47, 37, 1], ![0, 1, 2, 4, 5], ![2, 1, 4, 3, 0]⟩
  | true => ⟨![4, 34, 45, 49], ![43, 44, 10, 16], ![0, 1, 2, 4], ![1, 2, 0, 4]⟩

private def coverWitness (b : Bool) : RectangleCertificate (table b) (coverBase b) where
  left j := {x | ((rectangles b).left j).testBit x.val = true}
  right j := {y | ((rectangles b).right j).testBit y.val = true}
  cover := by
    change ∀ x y, table b x y = true ↔ ∃ j, ((rectangles b).left j).testBit x.val = true ∧
      ((rectangles b).right j).testBit y.val = true
    cases b <;> decide +kernel
  row := (rectangles b).row
  col := (rectangles b).col
  marked := by cases b <;> decide +kernel
  separate := by cases b <;> decide +kernel

/-- For any finite list of independent copies of the desk table and its complement,
their rank factors are respectively six and five. Their rectangle-cover factors
are five and four. The rank formula holds in every characteristic. -/
theorem mixed_polarity_profile (K : Type*) [Field K] {n : ℕ} (b : Fin n → Bool) :
    (incidence K (tableProduct (fun i => table (b i)))).rank = (∏ i, rankBase (b i)) ∧
    HasCoverNumber (tableProduct (fun i => table (b i))) (∏ i, coverBase (b i)) := by
  have h := tensorProduct_certificates K (fun i => table (b i))
  exact ⟨h.1.trans (Finset.prod_congr rfl fun i _ => single_rank K (b i)),
    h.2 (fun i => coverBase (b i)) (fun i => coverWitness (b i))⟩

end PEqualNP.Methods.Circuit1876247781
