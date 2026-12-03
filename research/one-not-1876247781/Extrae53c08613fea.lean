import BasisExtrae53c08613fea

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrae53c08613fea : localRefute wiresExtrae53c08613fea 57996438966 10 1 := by
  apply checkLocalSearch settingsExtrae53c08613fea validExtrae53c08613fea
  change rootsExtrae53c08613fea.all (fun s => !noptF 57996438966 13714596 57982724370 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
