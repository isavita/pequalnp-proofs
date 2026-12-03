import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cheap14Basis : List ℕ := [20, 260, 1280]
private noncomputable def check_cheap14 : { _u : Unit // acceptedCut cheap14Basis 1300 5 0 = true } :=
  ⟨(), by decide +kernel⟩
theorem cheap14 : localRefute cheap14Basis 1300 5 0 := verifiedCut check_cheap14.2

end PEqualNP.Outside.V_meta_124687__k15
