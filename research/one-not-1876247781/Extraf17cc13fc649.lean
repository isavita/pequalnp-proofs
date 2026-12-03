import BasisExtraf17cc13fc649

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraf17cc13fc649 : localRefute wiresExtraf17cc13fc649 24696157655 9 1 := by
  apply checkLocalSearch settingsExtraf17cc13fc649 validExtraf17cc13fc649
  change rootsExtraf17cc13fc649.all (fun s => !noptF 24696157655 1073824965 23622332690 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
