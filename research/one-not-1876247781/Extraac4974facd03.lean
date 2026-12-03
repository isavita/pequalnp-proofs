import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraac4974facd03 : List ℕ := [23, 1472, 94208, 1073745985, 2147491970, 17179935760]
private noncomputable def checkedExtraac4974facd03 : { _u : Unit // acceptedCut wiresExtraac4974facd03 24696157655 9 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtraac4974facd03 : localRefute wiresExtraac4974facd03 24696157655 9 1 := verifiedCut checkedExtraac4974facd03.2
end PEqualNP.Outside.V_meta_124687__k15
