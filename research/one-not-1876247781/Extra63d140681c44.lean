import BasisExtra63d140681c44

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra63d140681c44 : localRefute wiresExtra63d140681c44 511305630 10 1 := by
  apply checkLocalSearch settingsExtra63d140681c44 validExtra63d140681c44
  change rootsExtra63d140681c44.all (fun s => !noptF 511305630 240206980 271098650 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
