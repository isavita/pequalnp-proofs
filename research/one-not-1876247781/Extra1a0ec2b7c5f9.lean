import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra1a0ec2b7c5f9 : List ℕ := [1472, 94208, 385875968, 2181046400, 17448371200, 18538894400]
private noncomputable def checkedExtra1a0ec2b7c5f9 : { _u : Unit // acceptedCut wiresExtra1a0ec2b7c5f9 25082033600 9 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra1a0ec2b7c5f9 : localRefute wiresExtra1a0ec2b7c5f9 25082033600 9 1 := verifiedCut checkedExtra1a0ec2b7c5f9.2
end PEqualNP.Outside.V_meta_124687__k15
