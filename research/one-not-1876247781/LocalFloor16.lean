import LocalBasis16

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f16 : localRefute basis_f16 33806219200 10 1 := by
  apply checkLocalSearch config_f16 valid_f16
  change states_f16.all (fun s => !noptF 33806219200 1325483200 32480736000 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
