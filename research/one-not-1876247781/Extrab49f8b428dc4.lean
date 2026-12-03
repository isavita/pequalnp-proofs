import BasisExtrab49f8b428dc4

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrab49f8b428dc4 : localRefute wiresExtrab49f8b428dc4 31625172829 10 1 := by
  apply checkLocalSearch settingsExtrab49f8b428dc4 validExtrab49f8b428dc4
  change rootsExtrab49f8b428dc4.all (fun s => !noptF 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
