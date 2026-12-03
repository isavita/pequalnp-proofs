import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked14071200 : { u : Unit // acceptedCut INP_ALL 14071200 6 6 = true } := ⟨(), by decide +kernel⟩
theorem cheap14071200 : localRefute INP_ALL 14071200 6 6 := verifiedCut checked14071200.2

end PEqualNP.Outside.V_meta_123881_aux
