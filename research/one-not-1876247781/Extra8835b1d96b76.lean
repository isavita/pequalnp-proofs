import BasisExtra8835b1d96b76

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra8835b1d96b76 : localRefute wiresExtra8835b1d96b76 22900987200 8 1 := by
  apply checkLocalSearch settingsExtra8835b1d96b76 validExtra8835b1d96b76
  change rootsExtra8835b1d96b76.all (fun s => !noptF 22900987200 1157710912 21743276288 0x7ffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
