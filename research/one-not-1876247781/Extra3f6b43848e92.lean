import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3f6b43848e92 : List ℕ := [1728, 110592, 2147491968, 8589967872, 17179935744]
private noncomputable def checkedExtra3f6b43848e92 : { _u : Unit // acceptedCut wiresExtra3f6b43848e92 28991141568 7 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra3f6b43848e92 : localRefute wiresExtra3f6b43848e92 28991141568 7 1 := verifiedCut checkedExtra3f6b43848e92.2
end PEqualNP.Outside.V_meta_124687__k15
