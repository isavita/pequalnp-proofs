import BasisExtra085ecd828a12

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra085ecd828a12 : localRefute wiresExtra085ecd828a12 59056029175 10 1 := by
  apply checkLocalSearch settingsExtra085ecd828a12 validExtra085ecd828a12
  change rootsExtra085ecd828a12.all (fun s => !noptF 59056029175 1073824997 57982204178 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
