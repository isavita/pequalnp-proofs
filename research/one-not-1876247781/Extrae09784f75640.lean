import BasisExtrae09784f75640

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrae09784f75640 : localRefute wiresExtrae09784f75640 869010675 9 1 := by
  apply checkLocalSearch settingsExtrae09784f75640 validExtrae09784f75640
  change rootsExtrae09784f75640.all (fun s => !noptF 869010675 600048865 268961810 0x7fffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
