import BasisExtraca79171cb587

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraca79171cb587 : localRefute wiresExtraca79171cb587 352408896 7 1 := by
  apply checkLocalSearch settingsExtraca79171cb587 validExtraca79171cb587
  change rootsExtraca79171cb587.all (fun s => !noptF 352408896 83969088 268439808 0x3ffff 0x820820820820820 7 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
