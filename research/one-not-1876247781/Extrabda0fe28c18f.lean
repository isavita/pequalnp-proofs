import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrabda0fe28c18f : List ℕ := [155648, 532608, 1065216, 9961472]
private noncomputable def checkedExtrabda0fe28c18f : { _u : Unit // acceptedCut wiresExtrabda0fe28c18f 10119552 6 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtrabda0fe28c18f : localRefute wiresExtrabda0fe28c18f 10119552 6 1 := verifiedCut checkedExtrabda0fe28c18f.2
end PEqualNP.Outside.V_meta_124687__k15
