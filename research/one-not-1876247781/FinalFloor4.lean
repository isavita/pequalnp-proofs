import Part4B0
import Part4B3
import Part4B6
import Part4B9
import Part4B12
import Part4B15
import Part4B18
import Part4B21
import Part4B24
import Part4B27
import Part4B30
import Part4B33
import Part4U0
import Part4U3
import Part4U6
import Part4U9

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem finished4B : childrenB4.all failB4 = true := by
  rw [verifiedStates4B, fnEq4B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked4B0, checked4B1, checked4B2, checked4B3, checked4B4, checked4B5, checked4B6, checked4B7, checked4B8, checked4B9, checked4B10, checked4B11, checked4B12, checked4B13, checked4B14, checked4B15, checked4B16, checked4B17, checked4B18, checked4B19, checked4B20, checked4B21, checked4B22, checked4B23, checked4B24, checked4B25, checked4B26, checked4B27, checked4B28, checked4B29, checked4B30, checked4B31, checked4B32, checked4B33, checked4B34]
theorem finished4U : childrenU4.all failU4 = true := by
  rw [verifiedStates4U, fnEq4U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked4U0, checked4U1, checked4U2, checked4U3, checked4U4, checked4U5, checked4U6, checked4U7, checked4U8, checked4U9]
theorem shapeBound4 : localRefute shapeBasis4 25082033600 10 1 := by
  apply checkLocalSearch (target := val4) (ngoal := opp4) (m60 := pairs4) (guard := guard4)
    (binit := cash4) (lanes := cuts4) (inpw := words4) (by decide +kernel)
  · intro p hp
    simp only [cuts4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut4_0
    · exact cut4_1
    · exact cut4_2
    · exact cut4_3
    · exact cut4_4
    · exact cut4_5
    · exact cut4_6
  · exact splitSearch (roots := starts4) (depth := 7) [] [] (by decide +kernel)
      (by
        have h := finished4B
        unfold childrenB4 failB4 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
      (by
        have h := finished4U
        unfold childrenU4 failU4 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
