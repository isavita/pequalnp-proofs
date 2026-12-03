import RootLedger
import Verified3071

namespace PEqualNP.Outside.V_meta_124687__k15

def excludedWithFirstGate := 3071 :: excludedByRestriction

set_option maxRecDepth 100000 in
theorem twenty_seven_supports : excludedWithFirstGate.length = 27 ∧ excludedWithFirstGate.Nodup ∧
    (supportIDs.filter (fun i => !(excludedWithFirstGate.contains i))).length = 22 ∧
    ∀ mask ∈ excludedWithFirstGate, RootImpossible 14 mask := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro mask member
  rcases List.mem_cons.mp member with rfl | tail
  · exact root3071
  · exact twenty_six_supports.2.2 mask tail

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.twenty_seven_supports
