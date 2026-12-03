import BasisExtrada4bf4548627

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrada4bf4548627 : localRefute wiresExtrada4bf4548627 31625170944 8 1 := by
  apply checkLocalSearch settingsExtrada4bf4548627 validExtrada4bf4548627
  change rootsExtrada4bf4548627.all (fun s => !noptF 31625170944 1291927552 30333243392 0xfffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
