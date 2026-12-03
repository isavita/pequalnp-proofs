import LocalBasis2

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f2 : localRefute basis_f2 1005567739 11 1 := by
  apply checkLocalSearch config_f2 valid_f2
  change states_f2.all (fun s => !noptF 1005567739 734332129 271235610 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 11 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
