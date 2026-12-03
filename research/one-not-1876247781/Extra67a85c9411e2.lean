import BasisExtra67a85c9411e2

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra67a85c9411e2 : localRefute wiresExtra67a85c9411e2 56908537205 9 1 := by
  apply checkLocalSearch settingsExtra67a85c9411e2 validExtra67a85c9411e2
  change rootsExtra67a85c9411e2.all (fun s => !noptF 56908537205 1073824869 55834712336 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
