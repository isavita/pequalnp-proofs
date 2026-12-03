import BasisExtraecdad189c2f2

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraecdad189c2f2 : localRefute wiresExtraecdad189c2f2 973319866 9 1 := by
  apply checkLocalSearch settingsExtraecdad189c2f2 validExtraecdad189c2f2
  change rootsExtraecdad189c2f2.all (fun s => !noptF 973319866 704709792 268610074 0x7fffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
