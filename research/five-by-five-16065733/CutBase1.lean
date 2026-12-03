import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert1 : { _u : Unit // acceptedCut INP_ALL 913248 6 6 = true } :=
  ⟨(), by decide +kernel⟩

theorem cutBase1 : localRefute INP_ALL 913248 6 6 := verifiedCut cert1.2
end PEqualNP.Outside.V_meta_123881_aux
