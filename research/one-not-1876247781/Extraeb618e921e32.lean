import BasisExtraeb618e921e32

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraeb618e921e32 : localRefute wiresExtraeb618e921e32 889412928 8 1 := by
  apply checkLocalSearch settingsExtraeb618e921e32 validExtraeb618e921e32
  change rootsExtraeb618e921e32.all (fun s => !noptF 889412928 620840000 268572928 0x7ffffffff 0x820820820820820 8 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
