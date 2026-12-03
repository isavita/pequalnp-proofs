import BasisExtra7a4ede4acbf9

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra7a4ede4acbf9 : localRefute wiresExtra7a4ede4acbf9 954207744 7 1 := by
  apply checkLocalSearch settingsExtra7a4ede4acbf9 validExtra7a4ede4acbf9
  change rootsExtra7a4ede4acbf9.all (fun s => !noptF 954207744 683672576 270535168 0xfffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
