import BasisExtraab15261a07ab

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraab15261a07ab : localRefute wiresExtraab15261a07ab 63250108090 9 1 := by
  apply checkLocalSearch settingsExtraab15261a07ab validExtraab15261a07ab
  change rootsExtraab15261a07ab.all (fun s => !noptF 63250108090 704644256 62545463834 0xfffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
