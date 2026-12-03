import BasisExtrac340af3f6531

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac340af3f6531 : localRefute wiresExtrac340af3f6531 87381 7 1 := by
  apply checkLocalSearch settingsExtrac340af3f6531 validExtrac340af3f6531
  change rootsExtrac340af3f6531.all (fun s => !noptF 87381 83013 4368 0x3ffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
