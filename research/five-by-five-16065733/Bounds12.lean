import Lower11
import Construction

namespace PEqualNP.Outside.V_meta_123881_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem bounds_twelve_thirteen :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧
      Represents (fun i j : Fin 5 => Nat.testBit 16065733 (5 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C →
      Represents (fun i j : Fin 5 => Nat.testBit 16065733 (5 * i.val + j.val)) C → 12 ≤ C.size) := by
  exact ⟨upper13, fun C fan rep => full_lower lowerBudget11 C fan rep⟩

end PEqualNP.Outside.V_meta_123881_aux

#print axioms PEqualNP.Outside.V_meta_123881_aux.bounds_twelve_thirteen
