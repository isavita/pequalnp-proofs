import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked473536 : { u : Unit // acceptedCut INP_ALL 473536 5 5 = true } := ⟨(), by decide +kernel⟩
theorem cheap473536 : localRefute INP_ALL 473536 5 5 := verifiedCut checked473536.2

end PEqualNP.Outside.V_meta_123881_aux
