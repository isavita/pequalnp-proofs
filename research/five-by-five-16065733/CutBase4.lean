import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert4 : { _u : Unit // acceptedCut INP_ALL 507375 8 8 = true } :=
  ⟨(), by decide +kernel⟩

theorem cutBase4 : localRefute INP_ALL 507375 8 8 := verifiedCut cert4.2
end PEqualNP.Outside.V_meta_123881_aux
