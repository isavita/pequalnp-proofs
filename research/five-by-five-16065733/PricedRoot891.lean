import FiveSampling
import RootConfig12
import CoreLower958

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw891 : List Nat := [31, 992, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]

private theorem transferred891 : localRefute raw891 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis958) [13, 12, 10, 11, 14, 3, 2, 0, 1, 4, 18, 17, 15, 16, 19, 8, 7, 5, 6, 9, 23, 22, 20, 21, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower958

theorem excludedRoot891 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x891 :=
  dismissRestriction (basis := raw891) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred891)

end PEqualNP.Outside.V_meta_123881_aux
