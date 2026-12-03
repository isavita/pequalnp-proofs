import LocalBasis5

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert_f5 : localRefute basis_f5 59993190400 10 1 := by
  apply checkLocalSearch config_f5 valid_f5
  change states_f5.all (fun s => !noptF 59993190400 1742028800 58251161600 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
