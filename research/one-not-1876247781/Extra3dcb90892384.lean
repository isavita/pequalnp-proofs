import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3dcb90892384 : List ℕ := [6, 130, 384]
private noncomputable def checkedExtra3dcb90892384 : { _u : Unit // acceptedCut wiresExtra3dcb90892384 390 6 0 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra3dcb90892384 : localRefute wiresExtra3dcb90892384 390 6 0 := verifiedCut checkedExtra3dcb90892384.2
end PEqualNP.Outside.V_meta_124687__k15
