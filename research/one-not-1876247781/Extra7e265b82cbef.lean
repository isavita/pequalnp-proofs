import BasisExtra7e265b82cbef

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra7e265b82cbef : localRefute wiresExtra7e265b82cbef 16106189775 9 1 := by
  apply checkLocalSearch settingsExtra7e265b82cbef validExtra7e265b82cbef
  change rootsExtra7e265b82cbef.all (fun s => !noptF 16106189775 1073758405 15032431370 0xfffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
