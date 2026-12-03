import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrafc4791f13857 : List ℕ := [1408, 5767168, 369098752, 2181562496, 17452499968]
private noncomputable def checkedExtrafc4791f13857 : { _u : Unit // acceptedCut wiresExtrafc4791f13857 23997187456 7 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtrafc4791f13857 : localRefute wiresExtrafc4791f13857 23997187456 7 1 := verifiedCut checkedExtrafc4791f13857.2
end PEqualNP.Outside.V_meta_124687__k15
