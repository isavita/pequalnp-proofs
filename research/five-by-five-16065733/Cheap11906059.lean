import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked11906059 : { u : Unit // acceptedCut INP_ALL 11906059 6 6 = true } := ⟨(), by decide +kernel⟩
theorem cheap11906059 : localRefute INP_ALL 11906059 6 6 := verifiedCut checked11906059.2

end PEqualNP.Outside.V_meta_123881_aux
