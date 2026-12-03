import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123881_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness13 : Circuit := ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [16, 13]⟩,
    ⟨.or, [17, 9]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [19, 6]⟩,
    ⟨.or, [20, 18]⟩,
    ⟨.not, [21]⟩], 22⟩

theorem upper13 : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧
    Represents (fun i j : Fin 5 => Nat.testBit 16065733 (5*i.val+j.val)) C := by
  refine ⟨witness13, ?_, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness13]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · unfold Represents
    decide +kernel

end PEqualNP.Outside.V_meta_123881_aux
