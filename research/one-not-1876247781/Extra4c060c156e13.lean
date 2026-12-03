import BasisExtra4c060c156e13

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra4c060c156e13 : localRefute wiresExtra4c060c156e13 22900985856 7 1 := by
  apply checkLocalSearch settingsExtra4c060c156e13 validExtra4c060c156e13
  change rootsExtra4c060c156e13.all (fun s => !noptF 22900985856 1157709824 21743276032 0xfffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
