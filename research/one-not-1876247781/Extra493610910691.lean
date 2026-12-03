import BasisExtra493610910691

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra493610910691 : localRefute wiresExtra493610910691 988524160 9 1 := by
  apply checkLocalSearch settingsExtra493610910691 validExtra493610910691
  change rootsExtra493610910691.all (fun s => !noptF 988524160 717292672 271231488 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
