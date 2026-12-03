import BasisExtra002bcc0e51a2

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra002bcc0e51a2 : localRefute wiresExtra002bcc0e51a2 31625170973 9 1 := by
  apply checkLocalSearch settingsExtra002bcc0e51a2 validExtra002bcc0e51a2
  change rootsExtra002bcc0e51a2.all (fun s => !noptF 31625170973 1291927557 30333243416 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
