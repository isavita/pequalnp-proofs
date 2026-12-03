import BasisExtra7ebf5264d9e0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra7ebf5264d9e0 : localRefute wiresExtra7ebf5264d9e0 392000983 10 1 := by
  apply checkLocalSearch settingsExtra7ebf5264d9e0 validExtra7ebf5264d9e0
  change rootsExtra7ebf5264d9e0.all (fun s => !noptF 392000983 123028677 268972306 0x7ffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
