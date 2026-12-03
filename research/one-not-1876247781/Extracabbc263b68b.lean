import BasisExtracabbc263b68b

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtracabbc263b68b : localRefute wiresExtracabbc263b68b 922975735 10 1 := by
  apply checkLocalSearch settingsExtracabbc263b68b validExtracabbc263b68b
  change rootsExtracabbc263b68b.all (fun s => !noptF 922975735 654394597 268581138 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
