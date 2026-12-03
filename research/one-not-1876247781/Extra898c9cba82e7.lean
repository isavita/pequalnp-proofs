import BasisExtra898c9cba82e7

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra898c9cba82e7 : localRefute wiresExtra898c9cba82e7 869010675 9 1 := by
  apply checkLocalSearch settingsExtra898c9cba82e7 validExtra898c9cba82e7
  change rootsExtra898c9cba82e7.all (fun s => !noptF 869010675 600048865 268961810 0x7fffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
