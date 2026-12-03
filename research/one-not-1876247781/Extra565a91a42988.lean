import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra565a91a42988 : List ℕ := [21, 1344, 86016, 1073745985, 17179935760]
private noncomputable def checkedExtra565a91a42988 : { _u : Unit // acceptedCut wiresExtra565a91a42988 22548665685 7 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra565a91a42988 : localRefute wiresExtra565a91a42988 22548665685 7 1 := verifiedCut checkedExtra565a91a42988.2
end PEqualNP.Outside.V_meta_124687__k15
