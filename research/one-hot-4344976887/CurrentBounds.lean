import Bounds
import MonotoneLower16

namespace MonotoneMatrix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The one-hot table has an 18-gate realization and a 16-gate lower bound. -/
theorem current_bounds :
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4344976887 (6*i.val+j.val)) C) ∧
    (∀ C : Circuit, Monotone2 C → NestedCover.ReadsBack 12 C →
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4344976887 (6*i.val+j.val)) C →
      16 ≤ C.size) := ⟨upper18,fun C hm _ hr => ExactSearch.lower_bound_16 C hm hr⟩

#print axioms current_bounds
end MonotoneMatrix
