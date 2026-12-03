import BasisExtra8be5ab338185

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra8be5ab338185 : localRefute wiresExtra8be5ab338185 24702186967 10 1 := by
  apply checkLocalSearch settingsExtra8be5ab338185 validExtra8be5ab338185
  change rootsExtra8be5ab338185.all (fun s => !noptF 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
