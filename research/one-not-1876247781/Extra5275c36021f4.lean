import BasisExtra5275c36021f4

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra5275c36021f4 : localRefute wiresExtra5275c36021f4 971480697 10 1 := by
  apply checkLocalSearch settingsExtra5275c36021f4 validExtra5275c36021f4
  change rootsExtra5275c36021f4.all (fun s => !noptF 971480697 700777569 270703128 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
