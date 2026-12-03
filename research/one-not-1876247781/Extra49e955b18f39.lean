import BasisExtra49e955b18f39

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra49e955b18f39 : localRefute wiresExtra49e955b18f39 988524218 10 1 := by
  apply checkLocalSearch settingsExtra49e955b18f39 validExtra49e955b18f39
  change rootsExtra49e955b18f39.all (fun s => !noptF 988524218 717292704 271231514 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
