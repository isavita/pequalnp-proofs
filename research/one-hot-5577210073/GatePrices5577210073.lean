import PEqualNP.Library.MonotoneRectangleBound
import SignedTensor5577210073
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.OneHotMatrix5577210073
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound TensorRectangleCertificate

/-- A circuit using three AND gates, each fed only by ORs of input wires. -/
def threeAndWitness : Circuit :=
  ⟨[
    ⟨.or, [2, 9]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [7, 18]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [12, 19]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [13, 17]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.and, [20, 25]⟩,
    ⟨.and, [24, 23]⟩,
    ⟨.or, [26, 27]⟩,
    ⟨.or, [29, 28]⟩
  ], 30⟩

/-- Each signed factor contributes its exact rectangle-cover number. The circuit
computes the conjunction of the factors for `p = true` and its complement for
`p = false`. -/
theorem signed_product_gate_bound {I : Type*} [Fintype I] [DecidableEq I] (negative : I → Bool)
    {n m : Nat} (row : Fin n ≃ (I → Fin 6)) (col : Fin m ≃ (I → Fin 6))
    (C : Circuit) (hm : Monotone2 C) (p : Bool)
    (rep : Represents.Represents
      (fun i j => tableProduct (fun h => signedTable (negative h)) (row i) (col j) == p) C) :
    (∏ i, if negative i then 6 else 5) ≤ 2 ^ gateCount p C :=
  gate_bound_of_cover_number _ (signed_product_rank_and_cover ℚ negative).2 row col C hm p rep

/-- With any number of OR gates, the exact minimum number of AND gates on
the original table is three. One 19-gate circuit attains it. -/
theorem minimum_and_gates :
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ Represents.Represents (signedTable false) C ∧
      gateCount false C = 3 ∧ C.size = 19) ∧
    ∀ C : Circuit, Monotone2 C → Represents.Represents (signedTable false) C → 3 ≤ gateCount false C := by
  constructor
  · refine ⟨threeAndWitness, ?_, ?_, ?_, by decide +kernel, by decide⟩
    · simp [Monotone2, threeAndWitness]
    · unfold NestedCover.ReadsBack
      decide +kernel
    · decide +kernel
  · intro C hm rep
    let e := (Equiv.funUnique Unit (Fin 6)).symm
    have repr : Represents.Represents
        (fun i j => tableProduct (fun _ : Unit => signedTable true) (e i) (e j) == false) C := by
      intro i j
      rw [rep]
      simp [tableProduct, e, Equiv.funUnique, Equiv.piUnique, signedTable]
    have h := signed_product_gate_bound (fun _ : Unit => true) e e C hm false repr
    have lb : 6 ≤ 2 ^ gateCount false C := by simpa using h
    by_contra! small
    have contra := Nat.pow_le_pow_right (by decide : 0 < 2) (show gateCount false C ≤ 2 by omega)
    omega

#print axioms signed_product_gate_bound
#print axioms minimum_and_gates
end PEqualNP.OneHotMatrix5577210073
