import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert7 : { _u : Unit // acceptedCut INP_ALL 15153600 6 6 = true } :=
  ⟨(), by decide +kernel⟩

theorem cutBase7 : localRefute INP_ALL 15153600 6 6 := verifiedCut cert7.2
end PEqualNP.Outside.V_meta_123881_aux
