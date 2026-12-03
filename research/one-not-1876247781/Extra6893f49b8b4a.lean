import BasisExtra6893f49b8b4a

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra6893f49b8b4a : localRefute wiresExtra6893f49b8b4a 208050 7 1 := by
  apply checkLocalSearch settingsExtra6893f49b8b4a validExtra6893f49b8b4a
  change rootsExtra6893f49b8b4a.all (fun s => !noptF 208050 66720 141330 0xfffff 0x820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
