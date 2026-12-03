import BasisExtraf0c60f551144

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraf0c60f551144 : localRefute wiresExtraf0c60f551144 391906775 9 1 := by
  apply checkLocalSearch settingsExtraf0c60f551144 validExtraf0c60f551144
  change rootsExtraf0c60f551144.all (fun s => !noptF 391906775 122946757 268960018 0x7fffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
