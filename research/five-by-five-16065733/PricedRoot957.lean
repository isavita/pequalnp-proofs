import FiveSampling
import RootConfig12
import CoreLower990

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw957 : List Nat := [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]

private theorem transferred957 : localRefute raw957 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis990) [6, 5, 7, 8, 9, 1, 0, 2, 3, 4, 16, 15, 17, 18, 19, 11, 10, 12, 13, 14, 21, 20, 22, 23, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower990

theorem excludedRoot957 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x957 :=
  dismissRestriction (basis := raw957) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred957)

end PEqualNP.Outside.V_meta_123881_aux
