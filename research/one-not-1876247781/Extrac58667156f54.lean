import BasisExtrac58667156f54

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac58667156f54 : localRefute wiresExtrac58667156f54 220533 8 1 := by
  apply checkLocalSearch settingsExtrac58667156f54 validExtrac58667156f54
  change rootsExtrac58667156f54.all (fun s => !noptF 220533 83045 137488 0x7ffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
