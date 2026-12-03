import BasisExtra76b99d218c3e

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra76b99d218c3e : localRefute wiresExtra76b99d218c3e 55630049331 10 1 := by
  apply checkLocalSearch settingsExtra76b99d218c3e validExtra76b99d218c3e
  change rootsExtra76b99d218c3e.all (fun s => !noptF 55630049331 1673855009 53956194322 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
