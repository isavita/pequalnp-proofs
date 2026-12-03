import BasisExtrad6bcc2a77ca9

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrad6bcc2a77ca9 : localRefute wiresExtrad6bcc2a77ca9 528349120 10 1 := by
  apply checkLocalSearch settingsExtrad6bcc2a77ca9 validExtrad6bcc2a77ca9
  change rootsExtrad6bcc2a77ca9.all (fun s => !noptF 528349120 257246400 271102720 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
