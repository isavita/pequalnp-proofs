import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3f3f5d2edeb3 : List ℕ := [57, 3648, 134218248, 268436496, 536872992, 956301312]
private noncomputable def checkedExtra3f3f5d2edeb3 : { _u : Unit // acceptedCut wiresExtra3f3f5d2edeb3 956305017 7 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra3f3f5d2edeb3 : localRefute wiresExtra3f3f5d2edeb3 956305017 7 1 := verifiedCut checkedExtra3f3f5d2edeb3.2
end PEqualNP.Outside.V_meta_124687__k15
