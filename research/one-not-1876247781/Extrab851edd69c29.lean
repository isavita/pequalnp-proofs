import DataExtrab851edd69c29
import ChildExtrab851edd69c29B0
import ChildExtrab851edd69c29U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem allb851edd69c29B : (childb851edd69c29B).all boolb851edd69c29B = true := by
  rw [equalb851edd69c29B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesb851edd69c29B0, yesb851edd69c29B1, yesb851edd69c29B2, yesb851edd69c29B3, yesb851edd69c29B4, yesb851edd69c29B5, yesb851edd69c29B6, yesb851edd69c29B7, yesb851edd69c29B8, yesb851edd69c29B9, yesb851edd69c29B10, yesb851edd69c29B11, yesb851edd69c29B12, yesb851edd69c29B13, yesb851edd69c29B14]
private theorem allb851edd69c29U : (childb851edd69c29U).all boolb851edd69c29U = true := by
  rw [equalb851edd69c29U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesb851edd69c29U0, yesb851edd69c29U1, yesb851edd69c29U2, yesb851edd69c29U3, yesb851edd69c29U4, yesb851edd69c29U5]
theorem refuteExtrab851edd69c29 : localRefute wiresExtrab851edd69c29 16510910 10 1 := by
  apply checkLocalSearch settingsExtrab851edd69c29 validExtrab851edd69c29
  exact splitSearch (roots := rootsExtrab851edd69c29) (depth := 7) [] [] (by decide +kernel)
    (by have h := allb851edd69c29B
        unfold childb851edd69c29B boolb851edd69c29B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := allb851edd69c29U
        unfold childb851edd69c29U boolb851edd69c29U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
