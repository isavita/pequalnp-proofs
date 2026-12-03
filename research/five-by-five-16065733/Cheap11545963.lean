import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked11545963 : { u : Unit // acceptedCut INP_ALL 11545963 6 6 = true } := ⟨(), by decide +kernel⟩
theorem cheap11545963 : localRefute INP_ALL 11545963 6 6 := verifiedCut checked11545963.2

end PEqualNP.Outside.V_meta_123881_aux
