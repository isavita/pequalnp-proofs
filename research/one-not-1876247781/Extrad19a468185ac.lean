import BasisExtrad19a468185ac

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrad19a468185ac : localRefute wiresExtrad19a468185ac 31138633565 9 1 := by
  apply checkLocalSearch settingsExtrad19a468185ac validExtrad19a468185ac
  change rootsExtrad19a468185ac.all (fun s => !noptF 31138633565 1073824837 30064808728 0x7fffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
