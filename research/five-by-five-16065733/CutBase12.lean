import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert12 : { _u : Unit // acceptedCut INP_ALL 29223963 7 7 = true } :=
  ⟨(), by decide +kernel⟩

theorem cutBase12 : localRefute INP_ALL 29223963 7 7 := verifiedCut cert12.2
end PEqualNP.Outside.V_meta_123881_aux
