import BasisExtra3464931a70b0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra3464931a70b0 : localRefute wiresExtra3464931a70b0 851971200 7 1 := by
  apply checkLocalSearch settingsExtra3464931a70b0 validExtra3464931a70b0
  change rootsExtra3464931a70b0.all (fun s => !noptF 851971200 583009408 268961792 0x3ffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
