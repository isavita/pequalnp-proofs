import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked360811 : { u : Unit // acceptedCut INP_ALL 360811 5 5 = true } := ⟨(), by decide +kernel⟩
theorem cheap360811 : localRefute INP_ALL 360811 5 5 := verifiedCut checked360811.2

end PEqualNP.Outside.V_meta_123881_aux
