import BasisExtra12bcc6742b59

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra12bcc6742b59 : localRefute wiresExtra12bcc6742b59 57797729600 9 1 := by
  apply checkLocalSearch settingsExtra12bcc6742b59 validExtra12bcc6742b59
  change rootsExtra12bcc6742b59.all (fun s => !noptF 57797729600 1694581824 56103147776 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
