import Exact5577210073
import PEqualNP.Library.OneHotSubtableRestriction

namespace PEqualNP.OneHotSubtable
open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover Represents CircuitInputRestriction

variable {n m : Nat}

/-- Any one-hot table containing the checked six-by-six table inherits its
18-gate lower bound, plus one for every OR gate touching a deleted input. -/
theorem contains_table_5577210073 (A : Fin n → Fin m → Bool) (r : Fin 6 ↪ Fin n)
    (c : Fin 6 ↪ Fin m) (subtable : ∀ x y, A (r x) (c y) = Nat.testBit 5577210073 (6*x.val+y.val))
    (C : Circuit) (mono : Monotone2 C) (rep : Represents A C) :
    18 + C.gates.countP (readsFixedZero (vanishedInputs r c)) ≤ C.size := by
  have on : A (r 0) (c 0) = true := (subtable _ _).trans (by decide)
  have off : A (r 0) (c 1) = false := (subtable _ _).trans (by decide)
  obtain ⟨D,dm,dr,size,table⟩ := restrict_table A r c ⟨0,0,on⟩ ⟨0,1,off⟩ C mono rep
  have lower := Outside.V_meta_124220__k18.2 D dm dr (fun x y => (table x y).trans (subtable x y))
  omega

#print axioms contains_table_5577210073
end PEqualNP.OneHotSubtable
