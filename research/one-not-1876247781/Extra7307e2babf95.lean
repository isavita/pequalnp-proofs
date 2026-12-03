import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra7307e2babf95 : List ℕ := [50, 524418, 4195344, 13107200]
private noncomputable def checkedExtra7307e2babf95 : { _u : Unit // acceptedCut wiresExtra7307e2babf95 13110450 7 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra7307e2babf95 : localRefute wiresExtra7307e2babf95 13110450 7 1 := verifiedCut checkedExtra7307e2babf95.2
end PEqualNP.Outside.V_meta_124687__k15
