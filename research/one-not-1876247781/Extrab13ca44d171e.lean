import BasisExtrab13ca44d171e

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrab13ca44d171e : localRefute wiresExtrab13ca44d171e 16510910 10 1 := by
  apply checkLocalSearch settingsExtrab13ca44d171e validExtrab13ca44d171e
  change rootsExtrab13ca44d171e.all (fun s => !noptF 16510910 13714596 2796314 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
