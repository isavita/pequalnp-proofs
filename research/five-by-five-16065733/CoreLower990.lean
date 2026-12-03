import CoreSetup990

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private noncomputable def certified : { _u : Unit // coreRoots990.all (fun s => !noptF 507375 337093 170282 0xffffffffffffffff 0x820820820820820820820820820 10 10 s.ls s.pz s.ws) = true } := ⟨(), by decide +kernel⟩
theorem coreLower990 : localRefute coreBasis990 507375 10 10 := checkLocalSearch coreCfg990 corePrices990 certified.2

end PEqualNP.Outside.V_meta_123881_aux
