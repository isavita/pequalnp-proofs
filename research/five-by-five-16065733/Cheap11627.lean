import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked11627 : { u : Unit // acceptedCut INP_ALL 11627 5 5 = true } := ⟨(), by decide +kernel⟩
theorem cheap11627 : localRefute INP_ALL 11627 5 5 := verifiedCut checked11627.2

end PEqualNP.Outside.V_meta_123881_aux
