import BasisExtra7b93c91b1f6c

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra7b93c91b1f6c : localRefute wiresExtra7b93c91b1f6c 212211 8 1 := by
  apply checkLocalSearch settingsExtra7b93c91b1f6c validExtra7b93c91b1f6c
  change rootsExtra7b93c91b1f6c.all (fun s => !noptF 212211 66785 145426 0xfffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
