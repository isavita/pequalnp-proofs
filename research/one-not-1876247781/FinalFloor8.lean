import Part8B0
import Part8B3
import Part8B6
import Part8B9
import Part8B12
import Part8B15
import Part8B18
import Part8B21
import Part8B24
import Part8B27
import Part8U0
import Part8U3

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem finished8B : childrenB8.all failB8 = true := by
  rw [verifiedStates8B, fnEq8B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked8B0, checked8B1, checked8B2, checked8B3, checked8B4, checked8B5, checked8B6, checked8B7, checked8B8, checked8B9, checked8B10, checked8B11, checked8B12, checked8B13, checked8B14, checked8B15, checked8B16, checked8B17, checked8B18, checked8B19, checked8B20, checked8B21, checked8B22, checked8B23, checked8B24, checked8B25, checked8B26, checked8B27, checked8B28]
theorem finished8U : childrenU8.all failU8 = true := by
  rw [verifiedStates8U, fnEq8U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, checked8U0, checked8U1, checked8U2, checked8U3, checked8U4]
theorem shapeBound8 : localRefute shapeBasis8 8255455 11 1 := by
  apply checkLocalSearch (target := val8) (ngoal := opp8) (m60 := pairs8) (guard := guard8)
    (binit := cash8) (lanes := cuts8) (inpw := words8) (by decide +kernel)
  · intro p hp
    simp only [cuts8, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut8_0
    · exact cut8_1
    · exact cut8_2
    · exact cut8_3
    · exact cut8_4
    · exact cut8_5
    · exact cut8_6
  · exact splitSearch (roots := starts8) (depth := 8) [] [] (by decide +kernel)
      (by
        have h := finished8B
        unfold childrenB8 failB8 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
      (by
        have h := finished8U
        unfold childrenU8 failU8 at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
