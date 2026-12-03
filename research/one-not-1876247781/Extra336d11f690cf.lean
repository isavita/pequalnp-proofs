import BasisExtra336d11f690cf

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra336d11f690cf : localRefute wiresExtra336d11f690cf 24702186967 10 1 := by
  apply checkLocalSearch settingsExtra336d11f690cf validExtra336d11f690cf
  change rootsExtra336d11f690cf.all (fun s => !noptF 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
