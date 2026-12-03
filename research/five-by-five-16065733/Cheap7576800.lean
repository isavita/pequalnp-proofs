import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked7576800 : { u : Unit // acceptedCut INP_ALL 7576800 6 6 = true } := ⟨(), by decide +kernel⟩
theorem cheap7576800 : localRefute INP_ALL 7576800 6 6 := verifiedCut checked7576800.2

end PEqualNP.Outside.V_meta_123881_aux
