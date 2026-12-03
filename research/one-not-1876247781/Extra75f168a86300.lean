import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra75f168a86300 : List ℕ := [28672, 266304, 532608, 1835008]
private noncomputable def checkedExtra75f168a86300 : { _u : Unit // acceptedCut wiresExtra75f168a86300 1864128 7 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra75f168a86300 : localRefute wiresExtra75f168a86300 1864128 7 1 := verifiedCut checkedExtra75f168a86300.2
end PEqualNP.Outside.V_meta_124687__k15
