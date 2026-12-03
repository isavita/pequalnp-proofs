import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cheap13Basis : List ℕ := [77824, 318767104, 1090523136, 2181046272, 20401094656]
private noncomputable def check_cheap13 : { _u : Unit // acceptedCut cheap13Basis 20719939584 6 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem cheap13 : localRefute cheap13Basis 20719939584 6 1 := verifiedCut check_cheap13.2

end PEqualNP.Outside.V_meta_124687__k15
