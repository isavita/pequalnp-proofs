import BasisExtra20e0b09d1d5e

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra20e0b09d1d5e : localRefute wiresExtra20e0b09d1d5e 13315250 8 1 := by
  apply checkLocalSearch settingsExtra20e0b09d1d5e validExtra20e0b09d1d5e
  change rootsExtra20e0b09d1d5e.all (fun s => !noptF 13315250 12649632 665618 0xfffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
