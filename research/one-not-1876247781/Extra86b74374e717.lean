import BasisExtra86b74374e717

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra86b74374e717 : localRefute wiresExtra86b74374e717 55630049331 10 1 := by
  apply checkLocalSearch settingsExtra86b74374e717 validExtra86b74374e717
  change rootsExtra86b74374e717.all (fun s => !noptF 55630049331 1673855009 53956194322 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
