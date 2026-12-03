import BasisExtra77e5905e6734

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra77e5905e6734 : localRefute wiresExtra77e5905e6734 511305630 10 1 := by
  apply checkLocalSearch settingsExtra77e5905e6734 validExtra77e5905e6734
  change rootsExtra77e5905e6734.all (fun s => !noptF 511305630 240206980 271098650 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
