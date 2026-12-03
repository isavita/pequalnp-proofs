import BasisExtra98dec1fdaeda

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra98dec1fdaeda : localRefute wiresExtra98dec1fdaeda 56908537205 9 1 := by
  apply checkLocalSearch settingsExtra98dec1fdaeda validExtra98dec1fdaeda
  change rootsExtra98dec1fdaeda.all (fun s => !noptF 56908537205 1073824869 55834712336 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
