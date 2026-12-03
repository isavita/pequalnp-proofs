import BasisExtrafca573eeec55

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrafca573eeec55 : localRefute wiresExtrafca573eeec55 37581109475 7 1 := by
  apply checkLocalSearch settingsExtrafca573eeec55 validExtrafca573eeec55
  change rootsExtrafca573eeec55.all (fun s => !noptF 37581109475 1073742049 36507367426 0x7ffffffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
