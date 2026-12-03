import PEqualNP.Library.OneHotPackingGates
import Mathlib.Data.Fin.VecNotation

/-!
# A four-by-four table whose rectangle bound grows faster than its rank

The accepted cells form an eight-cycle in the bipartite graph on row and
column labels. Every accepting rectangle contains at most two of these edges.
-/

namespace PEqualNP.EightCycle

open PEqualNP.TensorRectangleCertificate PEqualNP.CircuitLowerBounds
open scoped BigOperators

def edges (x y : Fin 4) := decide (y = x ∨ y = x+1)

private def pack : RectanglePacking edges 8 2 where
  row := ![0,0,1,1,2,2,3,3]
  col := ![0,1,1,2,2,3,3,0]
  accepted := by decide +kernel
  bounded := by decide +kernel

private def rectangles : RectangleCertificate edges 4 where
  left i := {i}
  right i := {y | edges i y = true}
  cover := by intro x y; simp
  row := id
  col := id
  marked := by decide +kernel
  separate := by decide +kernel

private def first : Fin 3 → Fin 4 := ![0,1,2]
private def mix : Fin 4 → Fin 3 → ℤ := ![![1,0,0],![0,1,0],![0,0,1],![1,-1,1]]
private def inverse : Fin 3 → Fin 3 → ℤ := ![![1,-1,1],![0,1,-1],![0,0,1]]
private abbrev bit (b : Bool) : ℤ := if b then 1 else 0

private lemma integer_witness :
    (∀ i j, bit (edges i j) = ∑ k, mix i k * bit (edges (first k) j)) ∧
    (∀ i j, (∑ k, bit (edges (first i) (first k)) * inverse k j) = if i=j then 1 else 0) := by
  decide +kernel

private lemma single_rank (K : Type*) [Field K] : (incidence K edges).rank = 3 := by
  classical
  let M := incidence K edges
  let L : Matrix (Fin 4) (Fin 3) K := fun i j => (mix i j : K)
  let B := M.submatrix first id
  have generated : M = L*B := by
    ext i j
    have h := congrArg (fun z : ℤ => (z:K)) (integer_witness.1 i j)
    change (if edges i j then (1:K) else 0) = ∑ k, (mix i k : K) * (if edges (first k) j then 1 else 0)
    simpa [bit, mul_ite] using h
  let S := M.submatrix first first
  let inv : Matrix (Fin 3) (Fin 3) K := fun i j => (inverse i j : K)
  have minor : S*inv=1 := by
    ext i j
    have h := congrArg (fun z : ℤ => (z:K)) (integer_witness.2 i j)
    change (∑ k, (if edges (first i) (first k) then (1:K) else 0) * (inverse k j : K)) = if i=j then 1 else 0
    simpa [bit, ite_mul] using h
  change M.rank=3
  apply Nat.le_antisymm
  · calc
      M.rank = (L*B).rank := congrArg Matrix.rank generated
      _ ≤ L.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 3 := by simpa using Matrix.rank_le_card_width L
  · calc
      3 = (1 : Matrix (Fin 3) (Fin 3) K).rank := by simp
      _ = (S*inv).rank := congrArg Matrix.rank minor.symm
      _ ≤ S.rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_submatrix_le M first first

/-- For `t` copies, the rank over every field is `3^t` and the minimum
rectangle cover has `4^t` members. With a single active label on each side,
the very same table needs at least `2·4^t−3` gates of fan-in at most two. -/
theorem eightCycle_product_bounds (K : Type*) [Field K] (t : ℕ) :
    let T := tableProduct (fun _ : Fin t => edges)
    (incidence K T).rank = 3^t ∧ HasCoverNumber T (4^t) ∧
      ∀ (rows cols : (Fin t → Fin 4) ≃ Fin (4^t)) (C : Circuit),
        (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
        PEqualNP.Represents.Represents (fun x y => T (rows.symm x) (cols.symm y)) C →
        2*4^t ≤ C.size+3 := by
  have tensors := tensorProduct_certificates K (fun _ : Fin t => edges)
  refine ⟨by simpa [single_rank K] using tensors.1,
    by simpa using tensors.2 (fun _ => 4) (fun _ => rectangles), ?_⟩
  intro rows cols C fan h
  have bound := oneHot_product_packing_gate_bound rows cols (fun _ : Fin t => edges)
    (fun _ => 8) (fun _ => 2) (fun _ => pack) C fan h
  have scaled : 2*8^t ≤ (C.size+3)*2^t := by simpa using bound
  have eq : (8:ℕ)^t = 4^t*2^t := (mul_pow 4 2 t)
  rw [eq, ← Nat.mul_assoc] at scaled
  exact Nat.le_of_mul_le_mul_right scaled (Nat.two_pow_pos _)

end PEqualNP.EightCycle
