import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3855d5253212 : List ℕ := [1408, 90112, 369098752, 2181046400, 17448371200]
private noncomputable def checkedExtra3855d5253212 : { _u : Unit // acceptedCut wiresExtra3855d5253212 23991510400 8 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra3855d5253212 : localRefute wiresExtra3855d5253212 23991510400 8 1 := verifiedCut checkedExtra3855d5253212.2
end PEqualNP.Outside.V_meta_124687__k15
