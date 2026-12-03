import BasisExtra84edbe33d8ba

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra84edbe33d8ba : localRefute wiresExtra84edbe33d8ba 31146235741 10 1 := by
  apply checkLocalSearch settingsExtra84edbe33d8ba validExtra84edbe33d8ba
  change rootsExtra84edbe33d8ba.all (fun s => !noptF 31146235741 1079329861 30066905880 0xfffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
