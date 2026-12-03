import BasisExtraebbacb07829d

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraebbacb07829d : localRefute wiresExtraebbacb07829d 63250345658 10 1 := by
  apply checkLocalSearch settingsExtraebbacb07829d validExtraebbacb07829d
  change rootsExtraebbacb07829d.all (fun s => !noptF 63250345658 704709792 62545635866 0x7ffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
