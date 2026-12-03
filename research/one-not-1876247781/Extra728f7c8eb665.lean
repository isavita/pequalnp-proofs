import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra728f7c8eb665 : List ℕ := [51, 30146625, 34078850, 272630800, 855638016]
private noncomputable def checkedExtra728f7c8eb665 : { _u : Unit // acceptedCut wiresExtra728f7c8eb665 869010675 9 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra728f7c8eb665 : localRefute wiresExtra728f7c8eb665 869010675 9 1 := verifiedCut checkedExtra728f7c8eb665.2
end PEqualNP.Outside.V_meta_124687__k15
