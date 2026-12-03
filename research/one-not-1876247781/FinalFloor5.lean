import Part5B0
import Part5B3
import Part5B6
import Part5B9
import Part5B12
import Part5B15
import Part5B18
import Part5B21
import Part5B24
import Part5B27
import Part5B30
import Part5B33
import Part5B36
import Part5B39
import Part5B42
import Part5U0
import Part5U3
import Part5U6
import Part5U9

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem finished5B : childrenB5.all failB5 = true := by
  rw [verifiedStates5B, fnEq5B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked5B0, checked5B1, checked5B2, checked5B3, checked5B4, checked5B5, checked5B6, checked5B7, checked5B8, checked5B9, checked5B10, checked5B11, checked5B12, checked5B13, checked5B14, checked5B15, checked5B16, checked5B17, checked5B18, checked5B19, checked5B20, checked5B21, checked5B22, checked5B23, checked5B24, checked5B25, checked5B26, checked5B27, checked5B28, checked5B29, checked5B30, checked5B31, checked5B32, checked5B33, checked5B34, checked5B35, checked5B36, checked5B37, checked5B38, checked5B39, checked5B40, checked5B41, checked5B42, checked5B43]
theorem finished5U : childrenU5.all failU5 = true := by
  rw [verifiedStates5U, fnEq5U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked5U0, checked5U1, checked5U2, checked5U3, checked5U4, checked5U5, checked5U6, checked5U7, checked5U8, checked5U9]
theorem shapeBound5 : localRefute shapeBasis5 920350080 10 1 := by
  apply checkLocalSearch (target := val5) (ngoal := opp5) (m60 := pairs5) (guard := guard5)
    (binit := cash5) (lanes := cuts5) (inpw := words5) (by decide +kernel)
  · intro p hp
    simp only [cuts5, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut5_0
    · exact cut5_1
    · exact cut5_2
    · exact cut5_3
    · exact cut5_4
    · exact cut5_5
    · exact cut5_6
  · exact splitSearch (roots := starts5) (depth := 7) [] [] (by decide +kernel)
      (by
        have h := finished5B
        unfold childrenB5 failB5 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
      (by
        have h := finished5U
        unfold childrenU5 failU5 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
