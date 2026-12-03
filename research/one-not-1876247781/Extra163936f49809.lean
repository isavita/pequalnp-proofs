import DataExtra163936f49809
import ChildExtra163936f49809B0
import ChildExtra163936f49809B8
import ChildExtra163936f49809B16
import ChildExtra163936f49809B24
import ChildExtra163936f49809B32
import ChildExtra163936f49809U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all163936f49809B : (child163936f49809B).all bool163936f49809B = true := by
  rw [equal163936f49809B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes163936f49809B0, yes163936f49809B1, yes163936f49809B2, yes163936f49809B3, yes163936f49809B4, yes163936f49809B5, yes163936f49809B6, yes163936f49809B7, yes163936f49809B8, yes163936f49809B9, yes163936f49809B10, yes163936f49809B11, yes163936f49809B12, yes163936f49809B13, yes163936f49809B14, yes163936f49809B15, yes163936f49809B16, yes163936f49809B17, yes163936f49809B18, yes163936f49809B19, yes163936f49809B20, yes163936f49809B21, yes163936f49809B22, yes163936f49809B23, yes163936f49809B24, yes163936f49809B25, yes163936f49809B26, yes163936f49809B27, yes163936f49809B28, yes163936f49809B29, yes163936f49809B30, yes163936f49809B31, yes163936f49809B32, yes163936f49809B33, yes163936f49809B34]
private theorem all163936f49809U : (child163936f49809U).all bool163936f49809U = true := by
  rw [equal163936f49809U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes163936f49809U0, yes163936f49809U1, yes163936f49809U2, yes163936f49809U3, yes163936f49809U4, yes163936f49809U5, yes163936f49809U6, yes163936f49809U7]
theorem refuteExtra163936f49809 : localRefute wiresExtra163936f49809 31625172829 10 1 := by
  apply checkLocalSearch settingsExtra163936f49809 validExtra163936f49809
  exact splitSearch (roots := rootsExtra163936f49809) (depth := 7) [] [] (by decide +kernel)
    (by have h := all163936f49809B
        unfold child163936f49809B bool163936f49809B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all163936f49809U
        unfold child163936f49809U bool163936f49809U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
