import BasisExtra9624543dd5ba

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra9624543dd5ba : localRefute wiresExtra9624543dd5ba 486659904 8 1 := by
  apply checkLocalSearch settingsExtra9624543dd5ba validExtra9624543dd5ba
  change rootsExtra9624543dd5ba.all (fun s => !noptF 486659904 218186816 268473088 0x7ffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
