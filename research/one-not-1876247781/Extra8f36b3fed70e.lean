import BasisExtra8f36b3fed70e

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra8f36b3fed70e : localRefute wiresExtra8f36b3fed70e 55616683251 10 1 := by
  apply checkLocalSearch settingsExtra8f36b3fed70e validExtra8f36b3fed70e
  change rootsExtra8f36b3fed70e.all (fun s => !noptF 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
