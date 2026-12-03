import BasisExtrac6f8404d4ae3

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac6f8404d4ae3 : localRefute wiresExtrac6f8404d4ae3 58888252800 9 1 := by
  apply checkLocalSearch settingsExtrac6f8404d4ae3 validExtrac6f8404d4ae3
  change rootsExtrac6f8404d4ae3.all (fun s => !noptF 58888252800 637617280 58250635520 0x7fffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
