import BasisExtra3d9b72c4cbea

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra3d9b72c4cbea : localRefute wiresExtra3d9b72c4cbea 920350134 10 1 := by
  apply checkLocalSearch settingsExtra3d9b72c4cbea validExtra3d9b72c4cbea
  change rootsExtra3d9b72c4cbea.all (fun s => !noptF 920350134 651248804 269101330 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
