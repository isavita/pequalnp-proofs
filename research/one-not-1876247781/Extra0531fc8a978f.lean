import BasisExtra0531fc8a978f

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra0531fc8a978f : localRefute wiresExtra0531fc8a978f 8255455 10 1 := by
  apply checkLocalSearch settingsExtra0531fc8a978f validExtra0531fc8a978f
  change rootsExtra0531fc8a978f.all (fun s => !noptF 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
