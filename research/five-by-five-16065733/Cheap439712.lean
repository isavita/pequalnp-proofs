import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked439712 : { u : Unit // acceptedCut INP_ALL 439712 5 5 = true } := ⟨(), by decide +kernel⟩
theorem cheap439712 : localRefute INP_ALL 439712 5 5 := verifiedCut checked439712.2

end PEqualNP.Outside.V_meta_123881_aux
