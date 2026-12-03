import BasisExtraf47917369192

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraf47917369192 : localRefute wiresExtraf47917369192 195 6 0 := by
  apply checkLocalSearch settingsExtraf47917369192 validExtraf47917369192
  change rootsExtraf47917369192.all (fun s => !noptF 195 193 2 0x7 0x0 6 0 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
