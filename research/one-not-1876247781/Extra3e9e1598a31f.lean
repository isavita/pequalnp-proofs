import BasisExtra3e9e1598a31f

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra3e9e1598a31f : localRefute wiresExtra3e9e1598a31f 486659933 9 1 := by
  apply checkLocalSearch settingsExtra3e9e1598a31f validExtra3e9e1598a31f
  change rootsExtra3e9e1598a31f.all (fun s => !noptF 486659933 218186821 268473112 0x7fffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
