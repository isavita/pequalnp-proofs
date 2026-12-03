import BasisExtra758d94326b2d

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra758d94326b2d : localRefute wiresExtra758d94326b2d 869010675 9 1 := by
  apply checkLocalSearch settingsExtra758d94326b2d validExtra758d94326b2d
  change rootsExtra758d94326b2d.all (fun s => !noptF 869010675 600048865 268961810 0x7fffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
