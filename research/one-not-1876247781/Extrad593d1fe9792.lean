import BasisExtrad593d1fe9792

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrad593d1fe9792 : localRefute wiresExtrad593d1fe9792 14646775 10 1 := by
  apply checkLocalSearch settingsExtrad593d1fe9792 validExtrad593d1fe9792
  change rootsExtrad593d1fe9792.all (fun s => !noptF 14646775 13976805 669970 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
