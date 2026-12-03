import BasisExtrafbcca1f30564

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrafbcca1f30564 : localRefute wiresExtrafbcca1f30564 8255455 10 1 := by
  apply checkLocalSearch settingsExtrafbcca1f30564 validExtrafbcca1f30564
  change rootsExtrafbcca1f30564.all (fun s => !noptF 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
