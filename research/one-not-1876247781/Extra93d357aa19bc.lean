import BasisExtra93d357aa19bc

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra93d357aa19bc : localRefute wiresExtra93d357aa19bc 24702186967 10 1 := by
  apply checkLocalSearch settingsExtra93d357aa19bc validExtra93d357aa19bc
  change rootsExtra93d357aa19bc.all (fun s => !noptF 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
