import BasisExtrae09481ea9bd6

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrae09481ea9bd6 : localRefute wiresExtrae09481ea9bd6 195 5 0 := by
  apply checkLocalSearch settingsExtrae09481ea9bd6 validExtrae09481ea9bd6
  change rootsExtrae09481ea9bd6.all (fun s => !noptF 195 193 2 0x7 0x0 5 0 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
