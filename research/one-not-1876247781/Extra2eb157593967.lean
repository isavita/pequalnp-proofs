import BasisExtra2eb157593967

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra2eb157593967 : localRefute wiresExtra2eb157593967 50466061295 10 1 := by
  apply checkLocalSearch settingsExtra2eb157593967 validExtra2eb157593967
  change rootsExtra2eb157593967.all (fun s => !noptF 50466061295 1073758437 49392302858 0x7ffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
