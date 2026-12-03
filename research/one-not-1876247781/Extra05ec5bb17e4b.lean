import BasisExtra05ec5bb17e4b

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refuteExtra05ec5bb17e4b : localRefute wiresExtra05ec5bb17e4b 55616683200 9 1 := by
  apply checkLocalSearch settingsExtra05ec5bb17e4b validExtra05ec5bb17e4b
  change rootsExtra05ec5bb17e4b.all (fun s => !noptF 55616683200 1661011136 53955672064 0xffffffffffffffff 0x820820820820820 9 1 s.ls s.pz s.ws) = true
  decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
