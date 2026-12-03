import BasisExtra6aa4b03d9492

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra6aa4b03d9492 : localRefute wiresExtra6aa4b03d9492 528349120 10 1 := by
  apply checkLocalSearch settingsExtra6aa4b03d9492 validExtra6aa4b03d9492
  change rootsExtra6aa4b03d9492.all (fun s => !noptF 528349120 257246400 271102720 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
