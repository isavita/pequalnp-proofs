import BasisExtra436c3ca9ead4

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra436c3ca9ead4 : localRefute wiresExtra436c3ca9ead4 8255455 10 1 := by
  apply checkLocalSearch settingsExtra436c3ca9ead4 validExtra436c3ca9ead4
  change rootsExtra436c3ca9ead4.all (fun s => !noptF 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
