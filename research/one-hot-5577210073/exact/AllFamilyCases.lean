import FinalFamilyPart0
import FinalFamilyPart1
import FinalFamilyPart2
import FinalFamilyPart3
import FinalFamilyPart4
import FinalFamilyPart5
import FinalFamilyPart6
import FinalFamilyPart7
import FinalFamilyPart8
import FinalFamilyPart9
import FinalFamilyPart10
import FinalFamilyPart11
import FinalFamilyPart12
import FinalFamilyPart13
import FinalFamilyPart14
import SignalPriceRoster

namespace MonotoneMatrix5577210073.ExactReduction
open PEqualNP.Outside.V_meta_124220__k18_search Group4.Finite Group4.Fanout Target Target.Producer
open RosterReplay
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem allFamily : AllP impossible SignalPrices.retained := by
  rw [SignalPrices.retained_explicit]
  change AllP _ (familyPart0 ++ (familyPart1 ++ (familyPart2 ++ (familyPart3 ++ (familyPart4 ++ (familyPart5 ++ (familyPart6 ++ (familyPart7 ++ (familyPart8 ++ (familyPart9 ++ (familyPart10 ++ (familyPart11 ++ (familyPart12 ++ (familyPart13 ++ (familyPart14 ++ ([]))))))))))))))))
  exact (all_append verifiedfamilyPart0 (all_append verifiedfamilyPart1 (all_append verifiedfamilyPart2 (all_append verifiedfamilyPart3 (all_append verifiedfamilyPart4 (all_append verifiedfamilyPart5 (all_append verifiedfamilyPart6 (all_append verifiedfamilyPart7 (all_append verifiedfamilyPart8 (all_append verifiedfamilyPart9 (all_append verifiedfamilyPart10 (all_append verifiedfamilyPart11 (all_append verifiedfamilyPart12 (all_append verifiedfamilyPart13 (all_append verifiedfamilyPart14 all_nil)))))))))))))))
#print axioms allFamily
end MonotoneMatrix5577210073.ExactReduction
