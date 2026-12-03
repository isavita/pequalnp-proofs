import Part7B0
import Part7B3
import Part7B6
import Part7B9
import Part7B12
import Part7B15
import Part7B18
import Part7B21
import Part7B24
import Part7U0
import Part7U3
import Part7U6

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem finished7B : childrenB7.all failB7 = true := by
  rw [verifiedStates7B, fnEq7B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked7B0, checked7B1, checked7B2, checked7B3, checked7B4, checked7B5, checked7B6, checked7B7, checked7B8, checked7B9, checked7B10, checked7B11, checked7B12, checked7B13, checked7B14, checked7B15, checked7B16, checked7B17, checked7B18, checked7B19, checked7B20, checked7B21, checked7B22, checked7B23, checked7B24]
theorem finished7U : childrenU7.all failU7 = true := by
  rw [verifiedStates7U, fnEq7U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked7U0, checked7U1, checked7U2, checked7U3, checked7U4, checked7U5, checked7U6]
theorem shapeBound7 : localRefute shapeBasis7 33806219200 11 1 := by
  apply checkLocalSearch (target := val7) (ngoal := opp7) (m60 := pairs7) (guard := guard7)
    (binit := cash7) (lanes := cuts7) (inpw := words7) (by decide +kernel)
  · intro p hp
    simp only [cuts7, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut7_0
    · exact cut7_1
    · exact cut7_2
    · exact cut7_3
    · exact cut7_4
    · exact cut7_5
    · exact cut7_6
  · exact splitSearch (roots := starts7) (depth := 8) [] [] (by decide +kernel)
      (by
        have h := finished7B
        unfold childrenB7 failB7 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
      (by
        have h := finished7U
        unfold childrenU7 failU7 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
