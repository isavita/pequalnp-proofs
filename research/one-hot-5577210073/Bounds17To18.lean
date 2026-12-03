import FanoutLower17
import Upper18

namespace MonotoneMatrix5577210073
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The table has an 18-gate witness. Every monotone fan-in-two circuit
representing its 36 promised cells has at least 17 gates. -/
theorem bounds_17_to_18 :
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5577210073 (6*i.val+j.val)) C) ∧
    (∀ C : Circuit, Monotone2 C →
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5577210073 (6*i.val+j.val)) C →
      17 ≤ C.size) := by
  exact ⟨upper18, fun _ hm rep => Fanout.Target.lower hm rep⟩

#print axioms bounds_17_to_18
end MonotoneMatrix5577210073
