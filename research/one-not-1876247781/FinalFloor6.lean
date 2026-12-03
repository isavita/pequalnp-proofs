import Part6B0
import Part6B3
import Part6B6
import Part6B9
import Part6B12
import Part6B15
import Part6U0
import Part6U3

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem finished6B : childrenB6.all failB6 = true := by
  rw [verifiedStates6B, fnEq6B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked6B0, checked6B1, checked6B2, checked6B3, checked6B4, checked6B5, checked6B6, checked6B7, checked6B8, checked6B9, checked6B10, checked6B11, checked6B12, checked6B13, checked6B14, checked6B15]
theorem finished6U : childrenU6.all failU6 = true := by
  rw [verifiedStates6U, fnEq6U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked6U0, checked6U1, checked6U2, checked6U3]
theorem shapeBound6 : localRefute shapeBasis6 956538489 10 1 := by
  apply checkLocalSearch (target := val6) (ngoal := opp6) (m60 := pairs6) (guard := guard6)
    (binit := cash6) (lanes := cuts6) (inpw := words6) (by decide +kernel)
  · intro p hp
    simp only [cuts6, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut6_0
    · exact cut6_1
    · exact cut6_2
    · exact cut6_3
    · exact cut6_4
    · exact cut6_5
    · exact cut6_6
  · exact splitSearch (roots := starts6) (depth := 7) [] [] (by decide +kernel)
      (by
        have h := finished6B
        unfold childrenB6 failB6 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
      (by
        have h := finished6U
        unfold childrenU6 failU6 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
