import FiveSampling
import RootConfig12
import CoreLower958

namespace PEqualNP.Outside.V_meta_123881_aux

private def raw955 : List Nat := [31, 992, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]

private theorem transferred955 : localRefute raw955 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis958) [10, 11, 13, 12, 14, 15, 16, 18, 17, 19, 0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower958

theorem excludedRoot955 : ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 root12x955 :=
  dismissRestriction (basis := raw955) (region := 507375) (budget := 10) (by decide +kernel)
    (unboundedNegations transferred955)

end PEqualNP.Outside.V_meta_123881_aux
