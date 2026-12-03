import BasisExtraebc3ced155dd

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraebc3ced155dd : localRefute wiresExtraebc3ced155dd 51266911168 11 1 := by
  apply checkLocalSearch settingsExtraebc3ced155dd validExtraebc3ced155dd
  change rootsExtraebc3ced155dd.all (fun s => !noptF 51266911168 1871986880 49394924288 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 11 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
