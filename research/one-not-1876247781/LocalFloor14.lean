import LocalBasis14

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f14 : localRefute basis_f14 1005567680 10 1 := by
  apply checkLocalSearch config_f14 valid_f14
  change states_f14.all (fun s => !noptF 1005567680 734332096 271235584 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
