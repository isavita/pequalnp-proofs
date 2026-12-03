import DataExtra29edbf95ca96
import ChildExtra29edbf95ca96B0
import ChildExtra29edbf95ca96B32
import ChildExtra29edbf95ca96U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all29edbf95ca96B : (child29edbf95ca96B).all bool29edbf95ca96B = true := by
  rw [equal29edbf95ca96B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes29edbf95ca96B0, yes29edbf95ca96B1, yes29edbf95ca96B2, yes29edbf95ca96B3, yes29edbf95ca96B4, yes29edbf95ca96B5, yes29edbf95ca96B6, yes29edbf95ca96B7, yes29edbf95ca96B8, yes29edbf95ca96B9, yes29edbf95ca96B10, yes29edbf95ca96B11, yes29edbf95ca96B12, yes29edbf95ca96B13, yes29edbf95ca96B14, yes29edbf95ca96B15, yes29edbf95ca96B16, yes29edbf95ca96B17, yes29edbf95ca96B18, yes29edbf95ca96B19, yes29edbf95ca96B20, yes29edbf95ca96B21, yes29edbf95ca96B22, yes29edbf95ca96B23, yes29edbf95ca96B24, yes29edbf95ca96B25, yes29edbf95ca96B26, yes29edbf95ca96B27, yes29edbf95ca96B28, yes29edbf95ca96B29, yes29edbf95ca96B30, yes29edbf95ca96B31, yes29edbf95ca96B32]
private theorem all29edbf95ca96U : (child29edbf95ca96U).all bool29edbf95ca96U = true := by
  rw [equal29edbf95ca96U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes29edbf95ca96U0, yes29edbf95ca96U1, yes29edbf95ca96U2, yes29edbf95ca96U3, yes29edbf95ca96U4, yes29edbf95ca96U5, yes29edbf95ca96U6]
theorem refuteExtra29edbf95ca96 : localRefute wiresExtra29edbf95ca96 66537902080 10 1 := by
  apply checkLocalSearch settingsExtra29edbf95ca96 validExtra29edbf95ca96
  exact splitSearch (roots := rootsExtra29edbf95ca96) (depth := 7) [] [] (by decide +kernel)
    (by have h := all29edbf95ca96B
        unfold child29edbf95ca96B bool29edbf95ca96B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all29edbf95ca96U
        unfold child29edbf95ca96U bool29edbf95ca96U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
