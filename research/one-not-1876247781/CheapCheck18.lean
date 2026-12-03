import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cheap18Basis : List ℕ := [1920, 7864320, 34078848, 68157696, 136315392, 503316480]
private noncomputable def check_cheap18 : { _u : Unit // acceptedCut cheap18Basis 511182720 8 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem cheap18 : localRefute cheap18Basis 511182720 8 1 := verifiedCut check_cheap18.2

end PEqualNP.Outside.V_meta_124687__k15
