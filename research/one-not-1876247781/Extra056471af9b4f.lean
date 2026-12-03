import BasisExtra056471af9b4f

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra056471af9b4f : localRefute wiresExtra056471af9b4f 392000983 10 1 := by
  apply checkLocalSearch settingsExtra056471af9b4f validExtra056471af9b4f
  change rootsExtra056471af9b4f.all (fun s => !noptF 392000983 123028677 268972306 0x7ffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
