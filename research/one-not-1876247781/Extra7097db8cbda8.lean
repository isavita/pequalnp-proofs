import BasisExtra7097db8cbda8

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra7097db8cbda8 : localRefute wiresExtra7097db8cbda8 920350134 10 1 := by
  apply checkLocalSearch settingsExtra7097db8cbda8 validExtra7097db8cbda8
  change rootsExtra7097db8cbda8.all (fun s => !noptF 920350134 651248804 269101330 0xffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
