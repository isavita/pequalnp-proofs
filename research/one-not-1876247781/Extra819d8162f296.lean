import BasisExtra819d8162f296

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra819d8162f296 : localRefute wiresExtra819d8162f296 22900987200 8 1 := by
  apply checkLocalSearch settingsExtra819d8162f296 validExtra819d8162f296
  change rootsExtra819d8162f296.all (fun s => !noptF 22900987200 1157710912 21743276288 0x7ffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
