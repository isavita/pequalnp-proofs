import BasisExtrac67053cc993d

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac67053cc993d : localRefute wiresExtrac67053cc993d 33806219231 11 1 := by
  apply checkLocalSearch settingsExtrac67053cc993d validExtrac67053cc993d
  change rootsExtrac67053cc993d.all (fun s => !noptF 33806219231 1325483205 32480736026 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 11 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
