import BasisExtracdbcab5371ef

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtracdbcab5371ef : localRefute wiresExtracdbcab5371ef 851971250 8 1 := by
  apply checkLocalSearch settingsExtracdbcab5371ef validExtracdbcab5371ef
  change rootsExtracdbcab5371ef.all (fun s => !noptF 851971250 583009440 268961810 0x7ffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
