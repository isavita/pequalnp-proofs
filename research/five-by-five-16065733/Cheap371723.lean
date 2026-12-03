import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked371723 : { u : Unit // acceptedCut INP_ALL 371723 5 5 = true } := ⟨(), by decide +kernel⟩
theorem cheap371723 : localRefute INP_ALL 371723 5 5 := verifiedCut checked371723.2

end PEqualNP.Outside.V_meta_123881_aux
