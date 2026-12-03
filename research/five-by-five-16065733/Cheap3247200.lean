import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked3247200 : { u : Unit // acceptedCut INP_ALL 3247200 4 4 = true } := ⟨(), by decide +kernel⟩
theorem cheap3247200 : localRefute INP_ALL 3247200 4 4 := verifiedCut checked3247200.2

end PEqualNP.Outside.V_meta_123881_aux
