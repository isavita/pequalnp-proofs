import BasisExtra18ee95d5b30d

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra18ee95d5b30d : localRefute wiresExtra18ee95d5b30d 6125015 9 1 := by
  apply checkLocalSearch settingsExtra18ee95d5b30d validExtra18ee95d5b30d
  change rootsExtra18ee95d5b30d.all (fun s => !noptF 6125015 5588165 536850 0xfffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
