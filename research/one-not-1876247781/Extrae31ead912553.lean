import BasisExtrae31ead912553

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrae31ead912553 : localRefute wiresExtrae31ead912553 56908537205 9 1 := by
  apply checkLocalSearch settingsExtrae31ead912553 validExtrae31ead912553
  change rootsExtrae31ead912553.all (fun s => !noptF 56908537205 1073824869 55834712336 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
