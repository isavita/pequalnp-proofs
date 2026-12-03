import FiveSampling
import RootConfig12
import CoreLower990

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw893 : List Nat := [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]

private theorem transferred893 : localRefute raw893 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis990) [7, 8, 6, 5, 9, 17, 18, 16, 15, 19, 2, 3, 1, 0, 4, 12, 13, 11, 10, 14, 22, 23, 21, 20, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower990

theorem excludedRoot893 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x893 :=
  dismissRestriction (basis := raw893) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred893)

end PEqualNP.Outside.V_meta_123881_aux
