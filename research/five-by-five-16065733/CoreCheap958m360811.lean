import CoreBasis958

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private noncomputable def certificate : { _u : Unit // acceptedCut coreBasis958 360811 6 6 = true } := ⟨(), by decide +kernel⟩
theorem coreCheap958m360811 : localRefute coreBasis958 360811 6 6 := verifiedCut certificate.2

end PEqualNP.Outside.V_meta_123881_aux
