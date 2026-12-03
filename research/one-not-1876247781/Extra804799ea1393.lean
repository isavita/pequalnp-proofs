import BasisExtra804799ea1393

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra804799ea1393 : localRefute wiresExtra804799ea1393 1039654720 10 1 := by
  apply checkLocalSearch settingsExtra804799ea1393 validExtra804799ea1393
  change rootsExtra804799ea1393.all (fun s => !noptF 1039654720 768951360 270703360 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
