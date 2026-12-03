import BasisExtra9709d4abed64

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra9709d4abed64 : localRefute wiresExtra9709d4abed64 869219571 10 1 := by
  apply checkLocalSearch settingsExtra9709d4abed64 validExtra9709d4abed64
  change rootsExtra9709d4abed64.all (fun s => !noptF 869219571 600114401 269105170 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
