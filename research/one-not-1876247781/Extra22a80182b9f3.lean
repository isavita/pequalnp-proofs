import BasisExtra22a80182b9f3

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra22a80182b9f3 : localRefute wiresExtra22a80182b9f3 839068850 8 1 := by
  apply checkLocalSearch settingsExtra22a80182b9f3 validExtra22a80182b9f3
  change rootsExtra22a80182b9f3.all (fun s => !noptF 839068850 570492064 268576786 0xfffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
