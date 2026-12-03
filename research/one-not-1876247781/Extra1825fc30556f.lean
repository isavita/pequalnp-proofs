import BasisExtra1825fc30556f

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra1825fc30556f : localRefute wiresExtra1825fc30556f 55616683251 10 1 := by
  apply checkLocalSearch settingsExtra1825fc30556f validExtra1825fc30556f
  change rootsExtra1825fc30556f.all (fun s => !noptF 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
