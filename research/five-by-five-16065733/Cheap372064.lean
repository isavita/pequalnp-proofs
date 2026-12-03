import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked372064 : { u : Unit // acceptedCut INP_ALL 372064 5 5 = true } := ⟨(), by decide +kernel⟩
theorem cheap372064 : localRefute INP_ALL 372064 5 5 := verifiedCut checked372064.2

end PEqualNP.Outside.V_meta_123881_aux
