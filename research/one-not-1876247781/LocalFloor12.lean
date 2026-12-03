import LocalBasis12

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f12 : localRefute basis_f12 1005567680 10 1 := by
  apply checkLocalSearch config_f12 valid_f12
  change states_f12.all (fun s => !noptF 1005567680 734332096 271235584 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
