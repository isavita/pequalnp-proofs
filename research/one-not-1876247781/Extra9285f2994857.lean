import BasisExtra9285f2994857

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra9285f2994857 : localRefute wiresExtra9285f2994857 57797726208 8 1 := by
  apply checkLocalSearch settingsExtra9285f2994857 validExtra9285f2994857
  change rootsExtra9285f2994857.all (fun s => !noptF 57797726208 1694580736 56103145472 0xfffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
