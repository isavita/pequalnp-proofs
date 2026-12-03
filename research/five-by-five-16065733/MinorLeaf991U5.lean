import CoreBaseStates991

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private noncomputable def certk991yesU5 : { _u : Unit // k991testU k991U5 = true } := ⟨(), by decide +kernel⟩
theorem k991yesU5 : k991testU k991U5 = true := certk991yesU5.2
private noncomputable def certk991yesU6 : { _u : Unit // k991testU k991U6 = true } := ⟨(), by decide +kernel⟩
theorem k991yesU6 : k991testU k991U6 = true := certk991yesU6.2
end PEqualNP.Outside.V_meta_123881_aux
