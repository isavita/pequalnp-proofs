import BasisExtra411f3265a9e8

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra411f3265a9e8 : localRefute wiresExtra411f3265a9e8 8255455 10 1 := by
  apply checkLocalSearch settingsExtra411f3265a9e8 validExtra411f3265a9e8
  change rootsExtra411f3265a9e8.all (fun s => !noptF 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
