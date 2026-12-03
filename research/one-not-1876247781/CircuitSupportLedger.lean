import ExtendedLedger
import Validated2045
import Validated3807
import Validated3837
import Validated3963
import Validated4031

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxRecDepth 100000
def excludedSupports := [2045, 3807, 3837, 3963, 4031] ++ excludedWithFirstGate

theorem verified_supports : excludedSupports.length = 32 ∧ excludedSupports.Nodup ∧
    (supportIDs.filter (fun i => !(excludedSupports.contains i))).length = 17 ∧
    ∀ mask ∈ excludedSupports, RootImpossible 14 mask := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact ball_cons root2045 (ball_cons root3807 (ball_cons root3837 (ball_cons root3963 (ball_cons root4031 (twenty_seven_supports.2.2.2)))))

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.verified_supports
