import BasisExtrad14201e0d382

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrad14201e0d382 : localRefute wiresExtrad14201e0d382 224694 8 1 := by
  apply checkLocalSearch settingsExtrad14201e0d382 validExtrad14201e0d382
  change rootsExtrad14201e0d382.all (fun s => !noptF 224694 83108 141586 0xfffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
