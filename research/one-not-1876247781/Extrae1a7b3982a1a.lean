import BasisExtrae1a7b3982a1a

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrae1a7b3982a1a : localRefute wiresExtrae1a7b3982a1a 391906775 9 1 := by
  apply checkLocalSearch settingsExtrae1a7b3982a1a validExtrae1a7b3982a1a
  change rootsExtrae1a7b3982a1a.all (fun s => !noptF 391906775 122946757 268960018 0x7fffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
