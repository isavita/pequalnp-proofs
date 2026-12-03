import BasisExtra2ae6b7682fce

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra2ae6b7682fce : localRefute wiresExtra2ae6b7682fce 390 6 0 := by
  apply checkLocalSearch settingsExtra2ae6b7682fce validExtra2ae6b7682fce
  change rootsExtra2ae6b7682fce.all (fun s => !noptF 390 132 258 0xf 0x0 6 0 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
