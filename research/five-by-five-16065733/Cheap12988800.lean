import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked12988800 : { u : Unit // acceptedCut INP_ALL 12988800 4 4 = true } := ⟨(), by decide +kernel⟩
theorem cheap12988800 : localRefute INP_ALL 12988800 4 4 := verifiedCut checked12988800.2

end PEqualNP.Outside.V_meta_123881_aux
