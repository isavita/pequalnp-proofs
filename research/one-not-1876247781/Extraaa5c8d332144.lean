import BasisExtraaa5c8d332144

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraaa5c8d332144 : localRefute wiresExtraaa5c8d332144 56922430784 9 1 := by
  apply checkLocalSearch settingsExtraaa5c8d332144 validExtraaa5c8d332144
  change rootsExtraaa5c8d332144.all (fun s => !noptF 56922430784 1087718464 55834712320 0x7fffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
