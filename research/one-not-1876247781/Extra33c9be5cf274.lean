import BasisExtra33c9be5cf274

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra33c9be5cf274 : localRefute wiresExtra33c9be5cf274 988524218 10 1 := by
  apply checkLocalSearch settingsExtra33c9be5cf274 validExtra33c9be5cf274
  change rootsExtra33c9be5cf274.all (fun s => !noptF 988524218 717292704 271231514 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
