import FiveSampling
import RootConfig12
import CoreLower991

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw991 : List Nat := [31, 992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]

private theorem transferred991 : localRefute raw991 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis991) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower991

theorem excludedRoot991 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x991 :=
  dismissRestriction (basis := raw991) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred991)

end PEqualNP.Outside.V_meta_123881_aux
