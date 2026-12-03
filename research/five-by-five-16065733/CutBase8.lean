import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert8 : { _u : Unit // acceptedCut INP_ALL 14071200 6 6 = true } :=
  ⟨(), by decide +kernel⟩

theorem cutBase8 : localRefute INP_ALL 14071200 6 6 := verifiedCut cert8.2
end PEqualNP.Outside.V_meta_123881_aux
