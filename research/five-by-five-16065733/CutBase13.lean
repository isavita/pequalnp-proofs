import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert13 : { _u : Unit // acceptedCut INP_ALL 31359933 7 7 = true } :=
  ⟨(), by decide +kernel⟩

theorem cutBase13 : localRefute INP_ALL 31359933 7 7 := verifiedCut cert13.2
end PEqualNP.Outside.V_meta_123881_aux
