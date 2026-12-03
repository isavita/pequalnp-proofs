import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtracb8e8b1da911 : List ℕ := [40, 520, 2560]
private noncomputable def checkedExtracb8e8b1da911 : { _u : Unit // acceptedCut wiresExtracb8e8b1da911 2600 5 0 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtracb8e8b1da911 : localRefute wiresExtracb8e8b1da911 2600 5 0 := verifiedCut checkedExtracb8e8b1da911.2
end PEqualNP.Outside.V_meta_124687__k15
