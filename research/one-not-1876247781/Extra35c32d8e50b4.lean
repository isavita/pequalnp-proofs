import BasisExtra35c32d8e50b4

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra35c32d8e50b4 : localRefute wiresExtra35c32d8e50b4 63366479552 10 1 := by
  apply checkLocalSearch settingsExtra35c32d8e50b4 validExtra35c32d8e50b4
  change rootsExtra35c32d8e50b4.all (fun s => !noptF 63366479552 1086653632 62279825920 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
