import BasisExtrac182c39596cf

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac182c39596cf : localRefute wiresExtrac182c39596cf 87381 7 1 := by
  apply checkLocalSearch settingsExtrac182c39596cf validExtrac182c39596cf
  change rootsExtrac182c39596cf.all (fun s => !noptF 87381 83013 4368 0x3ffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
