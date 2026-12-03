import BasisExtrab22853755a13

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrab22853755a13 : localRefute wiresExtrab22853755a13 8255455 10 1 := by
  apply checkLocalSearch settingsExtrab22853755a13 validExtrab22853755a13
  change rootsExtrab22853755a13.all (fun s => !noptF 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
