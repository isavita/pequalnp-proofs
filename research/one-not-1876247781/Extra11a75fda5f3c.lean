import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra11a75fda5f3c : List ℕ := [20, 1040, 1280]
private noncomputable def checkedExtra11a75fda5f3c : { _u : Unit // acceptedCut wiresExtra11a75fda5f3c 1300 6 0 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra11a75fda5f3c : localRefute wiresExtra11a75fda5f3c 1300 6 0 := verifiedCut checkedExtra11a75fda5f3c.2
end PEqualNP.Outside.V_meta_124687__k15
