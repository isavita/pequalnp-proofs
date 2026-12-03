import BasisExtra13774293d836

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra13774293d836 : localRefute wiresExtra13774293d836 8255455 10 1 := by
  apply checkLocalSearch settingsExtra13774293d836 validExtra13774293d836
  change rootsExtra13774293d836.all (fun s => !noptF 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
