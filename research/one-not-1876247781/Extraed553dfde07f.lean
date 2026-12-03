import BasisExtraed553dfde07f

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraed553dfde07f : localRefute wiresExtraed553dfde07f 1056698240 10 1 := by
  apply checkLocalSearch settingsExtraed553dfde07f validExtraed553dfde07f
  change rootsExtraed553dfde07f.all (fun s => !noptF 1056698240 785466496 271231744 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
