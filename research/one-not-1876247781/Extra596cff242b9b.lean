import BasisExtra596cff242b9b

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra596cff242b9b : localRefute wiresExtra596cff242b9b 906194358 9 1 := by
  apply checkLocalSearch settingsExtra596cff242b9b validExtra596cff242b9b
  change rootsExtra596cff242b9b.all (fun s => !noptF 906194358 637617316 268577042 0x7fffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
