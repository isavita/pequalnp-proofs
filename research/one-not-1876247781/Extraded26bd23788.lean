import BasisExtraded26bd23788

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtraded26bd23788 : localRefute wiresExtraded26bd23788 31625172829 9 1 := by
  apply checkLocalSearch settingsExtraded26bd23788 validExtraded26bd23788
  change rootsExtraded26bd23788.all (fun s => !noptF 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
