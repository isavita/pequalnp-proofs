import BasisExtra5e6ed3e387ec

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra5e6ed3e387ec : localRefute wiresExtra5e6ed3e387ec 59993190455 11 1 := by
  apply checkLocalSearch settingsExtra5e6ed3e387ec validExtra5e6ed3e387ec
  change rootsExtra5e6ed3e387ec.all (fun s => !noptF 59993190455 1742028837 58251161618 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 11 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
