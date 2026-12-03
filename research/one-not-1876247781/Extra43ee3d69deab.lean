import BasisExtra43ee3d69deab

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra43ee3d69deab : localRefute wiresExtra43ee3d69deab 59056029175 10 1 := by
  apply checkLocalSearch settingsExtra43ee3d69deab validExtra43ee3d69deab
  change rootsExtra43ee3d69deab.all (fun s => !noptF 59056029175 1073824997 57982204178 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
