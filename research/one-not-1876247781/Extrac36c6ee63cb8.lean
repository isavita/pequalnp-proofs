import BasisExtrac36c6ee63cb8

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac36c6ee63cb8 : localRefute wiresExtrac36c6ee63cb8 54774414579 10 1 := by
  apply checkLocalSearch settingsExtrac36c6ee63cb8 validExtrac36c6ee63cb8
  change rootsExtrac36c6ee63cb8.all (fun s => !noptF 54774414579 1086653665 53687760914 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
