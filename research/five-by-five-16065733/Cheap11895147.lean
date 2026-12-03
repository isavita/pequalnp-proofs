import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked11895147 : { u : Unit // acceptedCut INP_ALL 11895147 6 6 = true } := ⟨(), by decide +kernel⟩
theorem cheap11895147 : localRefute INP_ALL 11895147 6 6 := verifiedCut checked11895147.2

end PEqualNP.Outside.V_meta_123881_aux
