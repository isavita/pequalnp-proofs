import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cheap17Basis : List ℕ := [53, 3392, 4161, 16644, 133152, 217088]
private noncomputable def check_cheap17 : { _u : Unit // acceptedCut cheap17Basis 220533 8 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem cheap17 : localRefute cheap17Basis 220533 8 1 := verifiedCut check_cheap17.2

end PEqualNP.Outside.V_meta_124687__k15
