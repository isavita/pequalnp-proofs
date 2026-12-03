import BasisExtraf6e714945d2d

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraf6e714945d2d : localRefute wiresExtraf6e714945d2d 65514491965 10 1 := by
  apply checkLocalSearch settingsExtraf6e714945d2d validExtraf6e714945d2d
  change rootsExtraf6e714945d2d.all (fun s => !noptF 65514491965 1087717413 64426774552 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
