import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra634c53caaa7c : List ℕ := [22, 524418, 4195344, 5767168]
private noncomputable def checkedExtra634c53caaa7c : { _u : Unit // acceptedCut wiresExtra634c53caaa7c 5768598 7 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra634c53caaa7c : localRefute wiresExtra634c53caaa7c 5768598 7 1 := verifiedCut checkedExtra634c53caaa7c.2
end PEqualNP.Outside.V_meta_124687__k15
