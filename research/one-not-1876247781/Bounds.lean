import Lower14
import Upper15

namespace Circuit1876247781

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem one_not_bounds :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 15 ∧
      Represents (fun i j : Fin 6 => Nat.testBit 1876247781 (6 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ 1 →
      Represents (fun i j : Fin 6 => Nat.testBit 1876247781 (6 * i.val + j.val)) C →
      14 ≤ C.size) := ⟨upper, fun _ => one_not_lower14⟩

end Circuit1876247781

#print axioms Circuit1876247781.one_not_bounds
