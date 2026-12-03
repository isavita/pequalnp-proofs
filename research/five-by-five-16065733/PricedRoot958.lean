import FiveSampling
import RootConfig12
import CoreLower958

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw958 : List Nat := [992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]

private theorem transferred958 : localRefute raw958 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis958) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower958

theorem excludedRoot958 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x958 :=
  dismissRestriction (basis := raw958) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred958)

end PEqualNP.Outside.V_meta_123881_aux
