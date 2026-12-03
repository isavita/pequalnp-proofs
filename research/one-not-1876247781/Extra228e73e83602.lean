import BasisExtra228e73e83602

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra228e73e83602 : localRefute wiresExtra228e73e83602 528349120 10 1 := by
  apply checkLocalSearch settingsExtra228e73e83602 validExtra228e73e83602
  change rootsExtra228e73e83602.all (fun s => !noptF 528349120 257246400 271102720 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
