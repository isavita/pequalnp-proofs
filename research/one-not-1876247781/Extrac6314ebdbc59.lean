import BasisExtrac6314ebdbc59

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac6314ebdbc59 : localRefute wiresExtrac6314ebdbc59 50478382016 10 1 := by
  apply checkLocalSearch settingsExtrac6314ebdbc59 validExtrac6314ebdbc59
  change rootsExtrac6314ebdbc59.all (fun s => !noptF 50478382016 1083457728 49394924288 0x7ffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
