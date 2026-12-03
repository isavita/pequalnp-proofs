import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

namespace MonotoneMatrix5577210073
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness18 : Circuit :=
  ⟨[
    ⟨.or, [3, 8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [14, 2]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [1, 17]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [7, 19]⟩,
    ⟨.and, [18, 20]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [22, 23]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.or, [7, 17]⟩,
    ⟨.and, [25, 26]⟩,
    ⟨.or, [24, 27]⟩,
    ⟨.or, [21, 28]⟩
  ], 29⟩

theorem upper18 : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5577210073 (6 * i.val + j.val)) C := by
  refine ⟨witness18, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, witness18]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

#print axioms upper18
end MonotoneMatrix5577210073
