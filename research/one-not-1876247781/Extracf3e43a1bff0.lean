import DataExtracf3e43a1bff0
import ChildExtracf3e43a1bff0B0
import ChildExtracf3e43a1bff0B32
import ChildExtracf3e43a1bff0B64
import ChildExtracf3e43a1bff0U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem allcf3e43a1bff0B : (childcf3e43a1bff0B).all boolcf3e43a1bff0B = true := by
  rw [equalcf3e43a1bff0B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yescf3e43a1bff0B0, yescf3e43a1bff0B1, yescf3e43a1bff0B2, yescf3e43a1bff0B3, yescf3e43a1bff0B4, yescf3e43a1bff0B5, yescf3e43a1bff0B6, yescf3e43a1bff0B7, yescf3e43a1bff0B8, yescf3e43a1bff0B9, yescf3e43a1bff0B10, yescf3e43a1bff0B11, yescf3e43a1bff0B12, yescf3e43a1bff0B13, yescf3e43a1bff0B14, yescf3e43a1bff0B15, yescf3e43a1bff0B16, yescf3e43a1bff0B17, yescf3e43a1bff0B18, yescf3e43a1bff0B19, yescf3e43a1bff0B20, yescf3e43a1bff0B21, yescf3e43a1bff0B22, yescf3e43a1bff0B23, yescf3e43a1bff0B24, yescf3e43a1bff0B25, yescf3e43a1bff0B26, yescf3e43a1bff0B27, yescf3e43a1bff0B28, yescf3e43a1bff0B29, yescf3e43a1bff0B30, yescf3e43a1bff0B31, yescf3e43a1bff0B32, yescf3e43a1bff0B33, yescf3e43a1bff0B34, yescf3e43a1bff0B35, yescf3e43a1bff0B36, yescf3e43a1bff0B37, yescf3e43a1bff0B38, yescf3e43a1bff0B39, yescf3e43a1bff0B40, yescf3e43a1bff0B41, yescf3e43a1bff0B42, yescf3e43a1bff0B43, yescf3e43a1bff0B44, yescf3e43a1bff0B45, yescf3e43a1bff0B46, yescf3e43a1bff0B47, yescf3e43a1bff0B48, yescf3e43a1bff0B49, yescf3e43a1bff0B50, yescf3e43a1bff0B51, yescf3e43a1bff0B52, yescf3e43a1bff0B53, yescf3e43a1bff0B54, yescf3e43a1bff0B55, yescf3e43a1bff0B56, yescf3e43a1bff0B57, yescf3e43a1bff0B58, yescf3e43a1bff0B59, yescf3e43a1bff0B60, yescf3e43a1bff0B61, yescf3e43a1bff0B62, yescf3e43a1bff0B63, yescf3e43a1bff0B64, yescf3e43a1bff0B65, yescf3e43a1bff0B66, yescf3e43a1bff0B67, yescf3e43a1bff0B68, yescf3e43a1bff0B69, yescf3e43a1bff0B70, yescf3e43a1bff0B71, yescf3e43a1bff0B72, yescf3e43a1bff0B73, yescf3e43a1bff0B74, yescf3e43a1bff0B75, yescf3e43a1bff0B76, yescf3e43a1bff0B77, yescf3e43a1bff0B78, yescf3e43a1bff0B79, yescf3e43a1bff0B80, yescf3e43a1bff0B81, yescf3e43a1bff0B82, yescf3e43a1bff0B83, yescf3e43a1bff0B84, yescf3e43a1bff0B85, yescf3e43a1bff0B86, yescf3e43a1bff0B87]
private theorem allcf3e43a1bff0U : (childcf3e43a1bff0U).all boolcf3e43a1bff0U = true := by
  rw [equalcf3e43a1bff0U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yescf3e43a1bff0U0, yescf3e43a1bff0U1, yescf3e43a1bff0U2, yescf3e43a1bff0U3, yescf3e43a1bff0U4, yescf3e43a1bff0U5, yescf3e43a1bff0U6, yescf3e43a1bff0U7, yescf3e43a1bff0U8, yescf3e43a1bff0U9, yescf3e43a1bff0U10, yescf3e43a1bff0U11, yescf3e43a1bff0U12, yescf3e43a1bff0U13, yescf3e43a1bff0U14, yescf3e43a1bff0U15, yescf3e43a1bff0U16]
theorem refuteExtracf3e43a1bff0 : localRefute wiresExtracf3e43a1bff0 63366479552 10 1 := by
  apply checkLocalSearch settingsExtracf3e43a1bff0 validExtracf3e43a1bff0
  exact splitSearch (roots := rootsExtracf3e43a1bff0) (depth := 7) [] [] (by decide +kernel)
    (by have h := allcf3e43a1bff0B
        unfold childcf3e43a1bff0B boolcf3e43a1bff0B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := allcf3e43a1bff0U
        unfold childcf3e43a1bff0U boolcf3e43a1bff0U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
