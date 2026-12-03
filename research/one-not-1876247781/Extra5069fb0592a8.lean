import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra5069fb0592a8 : List ℕ := [19, 33562626, 268501008, 318767104]
private noncomputable def checkedExtra5069fb0592a8 : { _u : Unit // acceptedCut wiresExtra5069fb0592a8 318844947 6 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra5069fb0592a8 : localRefute wiresExtra5069fb0592a8 318844947 6 1 := verifiedCut checkedExtra5069fb0592a8.2
end PEqualNP.Outside.V_meta_124687__k15
