import BasisExtra477e4d4c20c4

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra477e4d4c20c4 : localRefute wiresExtra477e4d4c20c4 16510910 10 1 := by
  apply checkLocalSearch settingsExtra477e4d4c20c4 validExtra477e4d4c20c4
  change rootsExtra477e4d4c20c4.all (fun s => !noptF 16510910 13714596 2796314 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
