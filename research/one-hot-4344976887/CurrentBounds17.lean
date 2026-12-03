import Bounds
import FanoutLower17

namespace MonotoneMatrix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The one-hot table has an 18-gate realization and a 17-gate lower bound. -/
theorem current_bounds_17 :
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4344976887 (6*i.val+j.val)) C) ∧
    (∀ C : Circuit, Monotone2 C → NestedCover.ReadsBack 12 C →
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4344976887 (6*i.val+j.val)) C →
      17 ≤ C.size) := ⟨upper18,fun C hm _ hr => Fanout.Target.lower hm hr⟩

#print axioms current_bounds_17
end MonotoneMatrix
