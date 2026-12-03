import BasisExtrac095d03e71ec

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac095d03e71ec : localRefute wiresExtrac095d03e71ec 391906752 7 1 := by
  apply checkLocalSearch settingsExtrac095d03e71ec validExtrac095d03e71ec
  change rootsExtrac095d03e71ec.all (fun s => !noptF 391906752 122946752 268960000 0x7ffffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
