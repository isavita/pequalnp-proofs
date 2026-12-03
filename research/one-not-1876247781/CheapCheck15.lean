import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cheap15Basis : List ℕ := [49, 3136, 4161, 133152, 200704]
private noncomputable def check_cheap15 : { _u : Unit // acceptedCut cheap15Basis 203889 6 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem cheap15 : localRefute cheap15Basis 203889 6 1 := verifiedCut check_cheap15.2

end PEqualNP.Outside.V_meta_124687__k15
