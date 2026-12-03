import BasisExtraf7c054629edd

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraf7c054629edd : localRefute wiresExtraf7c054629edd 13581555 9 1 := by
  apply checkLocalSearch settingsExtraf7c054629edd validExtraf7c054629edd
  change rootsExtraf7c054629edd.all (fun s => !noptF 13581555 12911841 669714 0x7fffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
