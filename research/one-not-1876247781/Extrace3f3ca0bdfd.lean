import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrace3f3ca0bdfd : List ℕ := [49, 66576, 133152, 200704]
private noncomputable def checkedExtrace3f3ca0bdfd : { _u : Unit // acceptedCut wiresExtrace3f3ca0bdfd 203889 6 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtrace3f3ca0bdfd : localRefute wiresExtrace3f3ca0bdfd 203889 6 1 := verifiedCut checkedExtrace3f3ca0bdfd.2
end PEqualNP.Outside.V_meta_124687__k15
