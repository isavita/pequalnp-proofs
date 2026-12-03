import RootConfig11

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def calculation : { u : Unit // test11 root11x1023 = true } := ⟨(), by decide +kernel⟩
theorem verified11x1023 : test11 root11x1023 = true := calculation.2

end PEqualNP.Outside.V_meta_123881_aux
