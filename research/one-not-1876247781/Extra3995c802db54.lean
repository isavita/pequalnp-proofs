import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3995c802db54 : List ℕ := [1344, 86016, 4294983936, 17179935744, 22548578304]
private noncomputable def checkedExtra3995c802db54 : { _u : Unit // acceptedCut wiresExtra3995c802db54 22548665664 6 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra3995c802db54 : localRefute wiresExtra3995c802db54 22548665664 6 1 := verifiedCut checkedExtra3995c802db54.2
end PEqualNP.Outside.V_meta_124687__k15
