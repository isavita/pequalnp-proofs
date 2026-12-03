import BasisExtra80223ba27563

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra80223ba27563 : localRefute wiresExtra80223ba27563 31632774976 10 1 := by
  apply checkLocalSearch settingsExtra80223ba27563 validExtra80223ba27563
  change rootsExtra80223ba27563.all (fun s => !noptF 31632774976 1297433664 30335341312 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
