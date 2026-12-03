import BasisExtrab2cee0f1c38b

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtrab2cee0f1c38b : localRefute wiresExtrab2cee0f1c38b 24702186967 10 1 := by
  apply checkLocalSearch settingsExtrab2cee0f1c38b validExtrab2cee0f1c38b
  change rootsExtrab2cee0f1c38b.all (fun s => !noptF 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
