import BasisExtra1dcd5e96385f

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra1dcd5e96385f : localRefute wiresExtra1dcd5e96385f 262143 10 1 := by
  apply checkLocalSearch settingsExtra1dcd5e96385f validExtra1dcd5e96385f
  change rootsExtra1dcd5e96385f.all (fun s => !noptF 262143 83173 178970 0xffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
