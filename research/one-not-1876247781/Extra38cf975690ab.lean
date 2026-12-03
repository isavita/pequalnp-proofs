import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra38cf975690ab : List ℕ := [7, 8322, 16644, 28672]
private noncomputable def checkedExtra38cf975690ab : { _u : Unit // acceptedCut wiresExtra38cf975690ab 29127 6 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra38cf975690ab : localRefute wiresExtra38cf975690ab 29127 6 1 := verifiedCut checkedExtra38cf975690ab.2
end PEqualNP.Outside.V_meta_124687__k15
