import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked3247203 : { u : Unit // acceptedCut INP_ALL 3247203 5 5 = true } := ⟨(), by decide +kernel⟩
theorem cheap3247203 : localRefute INP_ALL 3247203 5 5 := verifiedCut checked3247203.2

end PEqualNP.Outside.V_meta_123881_aux
