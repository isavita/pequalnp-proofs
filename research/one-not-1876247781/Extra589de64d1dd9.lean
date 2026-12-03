import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra589de64d1dd9 : List ℕ := [13369344, 855638016, 2181562368, 17452498944, 34904997888, 54760833024]
private noncomputable def checkedExtra589de64d1dd9 : { _u : Unit // acceptedCut wiresExtra589de64d1dd9 55629840384 7 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra589de64d1dd9 : localRefute wiresExtra589de64d1dd9 55629840384 7 1 := verifiedCut checkedExtra589de64d1dd9.2
end PEqualNP.Outside.V_meta_124687__k15
