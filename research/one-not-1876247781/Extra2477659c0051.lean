import BasisExtra2477659c0051

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra2477659c0051 : localRefute wiresExtra2477659c0051 55616683251 10 1 := by
  apply checkLocalSearch settingsExtra2477659c0051 validExtra2477659c0051
  change rootsExtra2477659c0051.all (fun s => !noptF 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
