import BasisExtrae20a7741d5a5

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrae20a7741d5a5 : localRefute wiresExtrae20a7741d5a5 54774414579 10 1 := by
  apply checkLocalSearch settingsExtrae20a7741d5a5 validExtrae20a7741d5a5
  change rootsExtrae20a7741d5a5.all (fun s => !noptF 54774414579 1086653665 53687760914 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
