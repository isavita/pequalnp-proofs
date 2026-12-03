import LocalBasis7

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f7 : localRefute basis_f7 990101243 10 1 := by
  apply checkLocalSearch config_f7 valid_f7
  change states_f7.all (fun s => !noptF 990101243 721487073 268614170 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
