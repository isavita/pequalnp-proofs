import CoreBasis991

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private noncomputable def certificate : { _u : Unit // acceptedCut coreBasis991 492015 7 7 = true } := ⟨(), by decide +kernel⟩
theorem coreCheap991m492015 : localRefute coreBasis991 492015 7 7 := verifiedCut certificate.2

end PEqualNP.Outside.V_meta_123881_aux
