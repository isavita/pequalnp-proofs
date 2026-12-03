import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtracddac6eff9ff : List ℕ := [7, 4161, 8322, 28672]
private noncomputable def checkedExtracddac6eff9ff : { _u : Unit // acceptedCut wiresExtracddac6eff9ff 29127 7 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtracddac6eff9ff : localRefute wiresExtracddac6eff9ff 29127 7 1 := verifiedCut checkedExtracddac6eff9ff.2
end PEqualNP.Outside.V_meta_124687__k15
