import FiveSampling
import RootConfig12
import CoreLower990

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw759 : List Nat := [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416]

private theorem transferred759 : localRefute raw759 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis990) [18, 17, 16, 15, 19, 8, 7, 6, 5, 9, 13, 12, 11, 10, 14, 3, 2, 1, 0, 4, 23, 22, 21, 20, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower990

theorem excludedRoot759 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x759 :=
  dismissRestriction (basis := raw759) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred759)

end PEqualNP.Outside.V_meta_123881_aux
