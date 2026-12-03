import BasisExtra3888eea73c0d

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra3888eea73c0d : localRefute wiresExtra3888eea73c0d 55616683251 10 1 := by
  apply checkLocalSearch settingsExtra3888eea73c0d validExtra3888eea73c0d
  change rootsExtra3888eea73c0d.all (fun s => !noptF 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
