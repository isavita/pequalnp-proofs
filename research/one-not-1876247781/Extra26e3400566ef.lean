import BasisExtra26e3400566ef

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra26e3400566ef : localRefute wiresExtra26e3400566ef 22900985856 7 1 := by
  apply checkLocalSearch settingsExtra26e3400566ef validExtra26e3400566ef
  change rootsExtra26e3400566ef.all (fun s => !noptF 22900985856 1157709824 21743276032 0xfffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
