import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra13dfedd2e0a7 : List ℕ := [5, 260, 320]
private noncomputable def checkedExtra13dfedd2e0a7 : { _u : Unit // acceptedCut wiresExtra13dfedd2e0a7 325 6 0 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra13dfedd2e0a7 : localRefute wiresExtra13dfedd2e0a7 325 6 0 := verifiedCut checkedExtra13dfedd2e0a7.2
end PEqualNP.Outside.V_meta_124687__k15
