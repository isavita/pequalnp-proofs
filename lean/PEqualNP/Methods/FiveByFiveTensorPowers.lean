import PEqualNP.Library.OneHotTensorProfiles

namespace PEqualNP.Outside.V_meta_123881_aux.TensorPowers

open CircuitLowerBounds OneHotTensorProfiles
open scoped BigOperators

def base (i j : Fin 5) := Nat.testBit 16065733 (5 * i.val + j.val)

def copies {t n m : ℕ} (row : (Fin t → Fin 5) ≃ Fin n) (col : (Fin t → Fin 5) ≃ Fin m)
    (u : Fin n) (v : Fin m) : Bool :=
  decide (∀ i, base (row.symm u i) (col.symm v i) = true)

/-- For each positive tensor power of this five-by-five table, in the
one-hot encoding of whole tuples, count the row and column wires needed
by any representing fan-in-two circuit. -/
theorem tensor_power_gate_lower (t : ℕ) {n m : ℕ}
    (row : (Fin (t+1) → Fin 5) ≃ Fin n) (col : (Fin (t+1) → Fin 5) ≃ Fin m)
    (C : Circuit) (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (correct : Represents.Represents (copies row col) C) :
    5 ^ (t+1) + 4 ^ (t+1) ≤ C.size + 2 := by
  have productRule (x y : Fin (t+1) → Fin 5) :
      copies row col (row x) (col y) = true ↔ ∀ i, base (x i) (y i) = true := by
    simp [copies]
  have rowCount : (nonemptyProfiles base).card = 5 := by decide +kernel
  have colCount : (nonemptyProfiles (fun y x => base x y)).card = 4 := by decide +kernel
  have lastCol : ∀ x : Fin 5, base x 4 = false := by decide +kernel
  let z : Fin (t+1) → Fin 5 := fun _ => 4
  have zero : (fun _ : Fin n => false) ∈ profiles (fun j i => copies row col i j) := by
    apply Finset.mem_image.mpr
    refine ⟨col z, Finset.mem_univ _, ?_⟩
    funext u
    apply Bool.eq_false_iff.mpr
    intro yes
    let x := row.symm u
    have accepts : copies row col (row x) (col z) = true := by simpa [x] using yes
    have impossible := (productRule x z).1 accepts 0
    simp [z, lastCol] at impossible
  have credit : zeroProfileCount (fun j i => copies row col i j) = 1 := by
    simp [zeroProfileCount,zero]
  have bound := tensor_profile_gate_bound row col (fun _ => base) (copies row col) productRule C fan correct
  simp only [rowCount, colCount, Finset.prod_const, Finset.card_univ, Fintype.card_fin, credit] at bound
  omega

end PEqualNP.Outside.V_meta_123881_aux.TensorPowers
