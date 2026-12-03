import BasisExtradc431656f214

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtradc431656f214 : localRefute wiresExtradc431656f214 8255455 10 1 := by
  apply checkLocalSearch settingsExtradc431656f214 validExtradc431656f214
  change rootsExtradc431656f214.all (fun s => !noptF 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
