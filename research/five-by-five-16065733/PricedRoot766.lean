import FiveSampling
import RootConfig12
import CoreLower958

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw766 : List Nat := [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416]

private theorem transferred766 : localRefute raw766 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis958) [2, 3, 0, 1, 4, 12, 13, 10, 11, 14, 7, 8, 5, 6, 9, 17, 18, 15, 16, 19, 22, 23, 20, 21, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower958

theorem excludedRoot766 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x766 :=
  dismissRestriction (basis := raw766) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred766)

end PEqualNP.Outside.V_meta_123881_aux
