import BasisExtrac8afe6f1a8cd

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac8afe6f1a8cd : localRefute wiresExtrac8afe6f1a8cd 31632774976 10 1 := by
  apply checkLocalSearch settingsExtrac8afe6f1a8cd validExtrac8afe6f1a8cd
  change rootsExtrac8afe6f1a8cd.all (fun s => !noptF 31632774976 1297433664 30335341312 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
