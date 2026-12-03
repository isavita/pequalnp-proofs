import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def cert11 : { _u : Unit // acceptedCut INP_ALL 16236015 8 8 = true } :=
  ⟨(), by decide +kernel⟩

theorem cutBase11 : localRefute INP_ALL 16236015 8 8 := verifiedCut cert11.2
end PEqualNP.Outside.V_meta_123881_aux
