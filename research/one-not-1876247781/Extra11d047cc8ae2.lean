import BasisExtra11d047cc8ae2

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra11d047cc8ae2 : localRefute wiresExtra11d047cc8ae2 988286650 9 1 := by
  apply checkLocalSearch settingsExtra11d047cc8ae2 validExtra11d047cc8ae2
  change rootsExtra11d047cc8ae2.all (fun s => !noptF 988286650 717227168 271059482 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
