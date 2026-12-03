import BasisExtra5d91cdb80377

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra5d91cdb80377 : localRefute wiresExtra5d91cdb80377 25088061440 9 1 := by
  apply checkLocalSearch settingsExtra5d91cdb80377 validExtra5d91cdb80377
  change rootsExtra5d91cdb80377.all (fun s => !noptF 25088061440 1196769280 23891292160 0x7fffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
