import DataExtrafc6a69bc6056
import ChildExtrafc6a69bc6056B0
import ChildExtrafc6a69bc6056U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem allfc6a69bc6056B : (childfc6a69bc6056B).all boolfc6a69bc6056B = true := by
  rw [equalfc6a69bc6056B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesfc6a69bc6056B0, yesfc6a69bc6056B1, yesfc6a69bc6056B2, yesfc6a69bc6056B3, yesfc6a69bc6056B4, yesfc6a69bc6056B5, yesfc6a69bc6056B6, yesfc6a69bc6056B7, yesfc6a69bc6056B8, yesfc6a69bc6056B9, yesfc6a69bc6056B10, yesfc6a69bc6056B11, yesfc6a69bc6056B12, yesfc6a69bc6056B13, yesfc6a69bc6056B14, yesfc6a69bc6056B15, yesfc6a69bc6056B16, yesfc6a69bc6056B17, yesfc6a69bc6056B18, yesfc6a69bc6056B19, yesfc6a69bc6056B20, yesfc6a69bc6056B21, yesfc6a69bc6056B22, yesfc6a69bc6056B23, yesfc6a69bc6056B24, yesfc6a69bc6056B25, yesfc6a69bc6056B26, yesfc6a69bc6056B27, yesfc6a69bc6056B28, yesfc6a69bc6056B29, yesfc6a69bc6056B30]
private theorem allfc6a69bc6056U : (childfc6a69bc6056U).all boolfc6a69bc6056U = true := by
  rw [equalfc6a69bc6056U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesfc6a69bc6056U0, yesfc6a69bc6056U1, yesfc6a69bc6056U2, yesfc6a69bc6056U3, yesfc6a69bc6056U4, yesfc6a69bc6056U5, yesfc6a69bc6056U6]
theorem refuteExtrafc6a69bc6056 : localRefute wiresExtrafc6a69bc6056 1056444350 10 1 := by
  apply checkLocalSearch settingsExtrafc6a69bc6056 validExtrafc6a69bc6056
  exact splitSearch (roots := rootsExtrafc6a69bc6056) (depth := 7) [] [] (by decide +kernel)
    (by have h := allfc6a69bc6056B
        unfold childfc6a69bc6056B boolfc6a69bc6056B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := allfc6a69bc6056U
        unfold childfc6a69bc6056U boolfc6a69bc6056U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
