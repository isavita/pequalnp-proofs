import BasisExtra2ab10a46f00e

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra2ab10a46f00e : localRefute wiresExtra2ab10a46f00e 22548664341 7 1 := by
  apply checkLocalSearch settingsExtra2ab10a46f00e validExtra2ab10a46f00e
  change rootsExtra2ab10a46f00e.all (fun s => !noptF 22548664341 1073823749 21474840592 0xfffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
