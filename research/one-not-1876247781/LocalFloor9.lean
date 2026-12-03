import LocalBasis9

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f9 : localRefute basis_f9 528349120 10 1 := by
  apply checkLocalSearch config_f9 valid_f9
  change states_f9.all (fun s => !noptF 528349120 257246400 271102720 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
