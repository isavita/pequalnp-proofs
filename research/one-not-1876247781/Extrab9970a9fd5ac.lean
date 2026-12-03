import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrab9970a9fd5ac : List ℕ := [1408, 5767168, 369098752, 2181562496, 17452499968]
private noncomputable def checkedExtrab9970a9fd5ac : { _u : Unit // acceptedCut wiresExtrab9970a9fd5ac 23997187456 8 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtrab9970a9fd5ac : localRefute wiresExtrab9970a9fd5ac 23997187456 8 1 := verifiedCut checkedExtrab9970a9fd5ac.2
end PEqualNP.Outside.V_meta_124687__k15
