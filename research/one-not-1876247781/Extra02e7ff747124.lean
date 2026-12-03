import BasisExtra02e7ff747124

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra02e7ff747124 : localRefute wiresExtra02e7ff747124 31625170973 9 1 := by
  apply checkLocalSearch settingsExtra02e7ff747124 validExtra02e7ff747124
  change rootsExtra02e7ff747124.all (fun s => !noptF 31625170973 1291927557 30333243416 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
