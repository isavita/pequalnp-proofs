import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked15153600 : { u : Unit // acceptedCut INP_ALL 15153600 6 6 = true } := ⟨(), by decide +kernel⟩
theorem cheap15153600 : localRefute INP_ALL 15153600 6 6 := verifiedCut checked15153600.2

end PEqualNP.Outside.V_meta_123881_aux
