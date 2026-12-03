import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def checked3244131 : { u : Unit // acceptedCut INP_ALL 3244131 4 4 = true } := ⟨(), by decide +kernel⟩
theorem cheap3244131 : localRefute INP_ALL 3244131 4 4 := verifiedCut checked3244131.2

end PEqualNP.Outside.V_meta_123881_aux
