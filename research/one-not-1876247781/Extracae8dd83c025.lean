import BasisExtracae8dd83c025

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtracae8dd83c025 : localRefute wiresExtracae8dd83c025 16510910 10 1 := by
  apply checkLocalSearch settingsExtracae8dd83c025 validExtracae8dd83c025
  change rootsExtracae8dd83c025.all (fun s => !noptF 16510910 13714596 2796314 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
