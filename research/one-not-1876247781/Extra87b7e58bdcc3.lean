import BasisExtra87b7e58bdcc3

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra87b7e58bdcc3 : localRefute wiresExtra87b7e58bdcc3 33294251999 11 1 := by
  apply checkLocalSearch settingsExtra87b7e58bdcc3 validExtra87b7e58bdcc3
  change rootsExtra87b7e58bdcc3.all (fun s => !noptF 33294251999 1079329989 32214922010 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 11 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
