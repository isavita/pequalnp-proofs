import FiveSampling
import RootConfig12
import CoreLower958

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw765 : List Nat := [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416]

private theorem transferred765 : localRefute raw765 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis958) [7, 8, 6, 5, 9, 17, 18, 16, 15, 19, 2, 3, 1, 0, 4, 12, 13, 11, 10, 14, 22, 23, 21, 20, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower958

theorem excludedRoot765 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x765 :=
  dismissRestriction (basis := raw765) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred765)

end PEqualNP.Outside.V_meta_123881_aux
