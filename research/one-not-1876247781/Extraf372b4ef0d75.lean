import BasisExtraf372b4ef0d75

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraf372b4ef0d75 : localRefute wiresExtraf372b4ef0d75 1040445374 10 1 := by
  apply checkLocalSearch settingsExtraf372b4ef0d75 validExtraf372b4ef0d75
  change rootsExtraf372b4ef0d75.all (fun s => !noptF 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
