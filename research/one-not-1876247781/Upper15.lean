import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace Circuit1876247781

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
    ⟨.or, [8, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [14, 6]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [17, 12]⟩,
    ⟨.or, [18, 16]⟩,
    ⟨.or, [18, 9]⟩,
    ⟨.or, [16, 0]⟩,
    ⟨.and, [21, 20]⟩,
    ⟨.or, [22, 3]⟩,
    ⟨.or, [23, 13]⟩,
    ⟨.and, [24, 19]⟩,
    ⟨.or, [25, 15]⟩], 26⟩

theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 15 ∧
      Represents (fun i j : Fin 6 => Nat.testBit 1876247781 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold Represents
    decide +kernel

end Circuit1876247781
