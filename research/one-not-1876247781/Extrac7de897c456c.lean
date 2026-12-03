import BasisExtrac7de897c456c

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrac7de897c456c : localRefute wiresExtrac7de897c456c 23991510400 8 1 := by
  apply checkLocalSearch settingsExtrac7de897c456c validExtrac7de897c456c
  change rootsExtrac7de897c456c.all (fun s => !noptF 23991510400 100746368 23890764032 0xfffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
