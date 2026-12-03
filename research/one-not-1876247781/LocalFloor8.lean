import LocalBasis8

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f8 : localRefute basis_f8 990101243 10 1 := by
  apply checkLocalSearch config_f8 valid_f8
  change states_f8.all (fun s => !noptF 990101243 721487073 268614170 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
