import BasisExtra6054bbb2fd6c

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra6054bbb2fd6c : localRefute wiresExtra6054bbb2fd6c 988524218 10 1 := by
  apply checkLocalSearch settingsExtra6054bbb2fd6c validExtra6054bbb2fd6c
  change rootsExtra6054bbb2fd6c.all (fun s => !noptF 988524218 717292704 271231514 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
