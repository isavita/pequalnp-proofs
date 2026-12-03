import FiveSampling
import RootConfig12
import CoreLower991

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw959 : List Nat := [31, 992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]

private theorem transferred959 : localRefute raw959 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis991) [6, 5, 7, 8, 9, 1, 0, 2, 3, 4, 16, 15, 17, 18, 19, 11, 10, 12, 13, 14, 21, 20, 22, 23, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower991

theorem excludedRoot959 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x959 :=
  dismissRestriction (basis := raw959) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred959)

end PEqualNP.Outside.V_meta_123881_aux
