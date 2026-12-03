import FiveSampling
import LiteralCases
import CoreLower990
import CoreLower958
import CoreBaseStates991

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def minorBasis991x0 : List Nat := [15, 480, 15360, 67650, 135300, 270600]
private theorem minor991x0 : localRefute minorBasis991x0 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis958) [16, 15, 18, 17, 19, 11, 10, 13, 12, 14, 6, 5, 8, 7, 9, 1, 0, 3, 2, 4, 21, 20, 23, 22, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower958
theorem block991x0 : ¬ feasibleBranch coreBasis991 507375 337093 coreCuts991 10 10 10 k991s0 := dismissRestriction (basis := minorBasis991x0) (region := 507375) (budget := 10) (by decide +kernel) minor991x0
def minorBasis991x1 : List Nat := [15, 480, 491520, 67650, 135300, 270600]
private theorem minor991x1 : localRefute minorBasis991x1 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis990) [10, 11, 13, 12, 14, 15, 16, 18, 17, 19, 0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower990
theorem block991x1 : ¬ feasibleBranch coreBasis991 507375 337093 coreCuts991 10 10 10 k991s1 := dismissRestriction (basis := minorBasis991x1) (region := 507375) (budget := 10) (by decide +kernel) minor991x1
def minorBasis991x2 : List Nat := [15, 15360, 491520, 67650, 135300, 270600]
private theorem minor991x2 : localRefute minorBasis991x2 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis958) [6, 5, 7, 8, 9, 1, 0, 2, 3, 4, 16, 15, 17, 18, 19, 11, 10, 12, 13, 14, 21, 20, 22, 23, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower958
theorem block991x2 : ¬ feasibleBranch coreBasis991 507375 337093 coreCuts991 10 10 10 k991s2 := dismissRestriction (basis := minorBasis991x2) (region := 507375) (budget := 10) (by decide +kernel) minor991x2
def minorBasis991x3 : List Nat := [480, 15360, 491520, 67650, 135300, 270600]
private theorem minor991x3 : localRefute minorBasis991x3 507375 10 10 := by
  apply transfer_sampled_floor (B := 507375) (known := coreBasis990) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · exact coreLower990
theorem block991x3 : ¬ feasibleBranch coreBasis991 507375 337093 coreCuts991 10 10 10 k991s3 := dismissRestriction (basis := minorBasis991x3) (region := 507375) (budget := 10) (by decide +kernel) minor991x3
end PEqualNP.Outside.V_meta_123881_aux
