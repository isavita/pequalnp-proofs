import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert2 : { _u : Unit // acceptedCut INP_ALL 1016831 7 7 = true } :=
  ⟨(), by decide +kernel⟩

theorem cutBase2 : localRefute INP_ALL 1016831 7 7 := verifiedCut cert2.2
end PEqualNP.Outside.V_meta_123881_aux
