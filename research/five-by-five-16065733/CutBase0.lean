import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert0 : { _u : Unit // acceptedCut INP_ALL 507360 7 7 = true } :=
  ⟨(), by decide +kernel⟩

theorem cutBase0 : localRefute INP_ALL 507360 7 7 := verifiedCut cert0.2
end PEqualNP.Outside.V_meta_123881_aux
