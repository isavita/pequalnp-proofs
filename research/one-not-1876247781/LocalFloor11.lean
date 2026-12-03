import LocalBasis11

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f11 : localRefute basis_f11 937393600 10 1 := by
  apply checkLocalSearch config_f11 valid_f11
  change states_f11.all (fun s => !noptF 937393600 668288192 269105408 0x7ffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
