import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra736236d12454 : List ℕ := [448, 8322, 16644, 28672]
private noncomputable def checkedExtra736236d12454 : { _u : Unit // acceptedCut wiresExtra736236d12454 29127 6 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra736236d12454 : localRefute wiresExtra736236d12454 29127 6 1 := verifiedCut checkedExtra736236d12454.2
end PEqualNP.Outside.V_meta_124687__k15
