import BasisExtra1021ca75c2d2

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra1021ca75c2d2 : localRefute wiresExtra1021ca75c2d2 58888252800 9 1 := by
  apply checkLocalSearch settingsExtra1021ca75c2d2 validExtra1021ca75c2d2
  change rootsExtra1021ca75c2d2.all (fun s => !noptF 58888252800 637617280 58250635520 0x7fffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
