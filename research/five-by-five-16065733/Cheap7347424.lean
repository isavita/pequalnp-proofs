import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked7347424 : { u : Unit // acceptedCut INP_ALL 7347424 4 4 = true } := ⟨(), by decide +kernel⟩
theorem cheap7347424 : localRefute INP_ALL 7347424 4 4 := verifiedCut checked7347424.2

end PEqualNP.Outside.V_meta_123881_aux
