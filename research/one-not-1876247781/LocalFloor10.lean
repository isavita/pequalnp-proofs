import LocalBasis10

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f10 : localRefute basis_f10 14646775 10 1 := by
  apply checkLocalSearch config_f10 valid_f10
  change states_f10.all (fun s => !noptF 14646775 13976805 669970 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
