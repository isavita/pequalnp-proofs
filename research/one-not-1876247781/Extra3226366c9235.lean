import BasisExtra3226366c9235

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra3226366c9235 : localRefute wiresExtra3226366c9235 392000983 10 1 := by
  apply checkLocalSearch settingsExtra3226366c9235 validExtra3226366c9235
  change rootsExtra3226366c9235.all (fun s => !noptF 392000983 123028677 268972306 0x7ffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
