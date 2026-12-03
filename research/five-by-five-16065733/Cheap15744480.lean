import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked15744480 : { u : Unit // acceptedCut INP_ALL 15744480 5 5 = true } := ⟨(), by decide +kernel⟩
theorem cheap15744480 : localRefute INP_ALL 15744480 5 5 := verifiedCut checked15744480.2

end PEqualNP.Outside.V_meta_123881_aux
