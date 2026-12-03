import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3f3ee9f5f935 : List ℕ := [21, 1344, 86016, 4294983940, 17179935760, 22548578304]
private noncomputable def checkedExtra3f3ee9f5f935 : { _u : Unit // acceptedCut wiresExtra3f3ee9f5f935 22548665685 8 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra3f3ee9f5f935 : localRefute wiresExtra3f3ee9f5f935 22548665685 8 1 := verifiedCut checkedExtra3f3ee9f5f935.2
end PEqualNP.Outside.V_meta_124687__k15
