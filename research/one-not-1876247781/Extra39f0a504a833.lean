import DataExtra39f0a504a833
import ChildExtra39f0a504a833B0
import ChildExtra39f0a504a833B32
import ChildExtra39f0a504a833B64
import ChildExtra39f0a504a833B96
import ChildExtra39f0a504a833U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all39f0a504a833B : (child39f0a504a833B).all bool39f0a504a833B = true := by
  rw [equal39f0a504a833B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes39f0a504a833B0, yes39f0a504a833B1, yes39f0a504a833B2, yes39f0a504a833B3, yes39f0a504a833B4, yes39f0a504a833B5, yes39f0a504a833B6, yes39f0a504a833B7, yes39f0a504a833B8, yes39f0a504a833B9, yes39f0a504a833B10, yes39f0a504a833B11, yes39f0a504a833B12, yes39f0a504a833B13, yes39f0a504a833B14, yes39f0a504a833B15, yes39f0a504a833B16, yes39f0a504a833B17, yes39f0a504a833B18, yes39f0a504a833B19, yes39f0a504a833B20, yes39f0a504a833B21, yes39f0a504a833B22, yes39f0a504a833B23, yes39f0a504a833B24, yes39f0a504a833B25, yes39f0a504a833B26, yes39f0a504a833B27, yes39f0a504a833B28, yes39f0a504a833B29, yes39f0a504a833B30, yes39f0a504a833B31, yes39f0a504a833B32, yes39f0a504a833B33, yes39f0a504a833B34, yes39f0a504a833B35, yes39f0a504a833B36, yes39f0a504a833B37, yes39f0a504a833B38, yes39f0a504a833B39, yes39f0a504a833B40, yes39f0a504a833B41, yes39f0a504a833B42, yes39f0a504a833B43, yes39f0a504a833B44, yes39f0a504a833B45, yes39f0a504a833B46, yes39f0a504a833B47, yes39f0a504a833B48, yes39f0a504a833B49, yes39f0a504a833B50, yes39f0a504a833B51, yes39f0a504a833B52, yes39f0a504a833B53, yes39f0a504a833B54, yes39f0a504a833B55, yes39f0a504a833B56, yes39f0a504a833B57, yes39f0a504a833B58, yes39f0a504a833B59, yes39f0a504a833B60, yes39f0a504a833B61, yes39f0a504a833B62, yes39f0a504a833B63, yes39f0a504a833B64, yes39f0a504a833B65, yes39f0a504a833B66, yes39f0a504a833B67, yes39f0a504a833B68, yes39f0a504a833B69, yes39f0a504a833B70, yes39f0a504a833B71, yes39f0a504a833B72, yes39f0a504a833B73, yes39f0a504a833B74, yes39f0a504a833B75, yes39f0a504a833B76, yes39f0a504a833B77, yes39f0a504a833B78, yes39f0a504a833B79, yes39f0a504a833B80, yes39f0a504a833B81, yes39f0a504a833B82, yes39f0a504a833B83, yes39f0a504a833B84, yes39f0a504a833B85, yes39f0a504a833B86, yes39f0a504a833B87, yes39f0a504a833B88, yes39f0a504a833B89, yes39f0a504a833B90, yes39f0a504a833B91, yes39f0a504a833B92, yes39f0a504a833B93, yes39f0a504a833B94, yes39f0a504a833B95, yes39f0a504a833B96, yes39f0a504a833B97, yes39f0a504a833B98, yes39f0a504a833B99, yes39f0a504a833B100, yes39f0a504a833B101, yes39f0a504a833B102, yes39f0a504a833B103, yes39f0a504a833B104, yes39f0a504a833B105, yes39f0a504a833B106]
private theorem all39f0a504a833U : (child39f0a504a833U).all bool39f0a504a833U = true := by
  rw [equal39f0a504a833U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes39f0a504a833U0, yes39f0a504a833U1, yes39f0a504a833U2, yes39f0a504a833U3, yes39f0a504a833U4, yes39f0a504a833U5, yes39f0a504a833U6, yes39f0a504a833U7, yes39f0a504a833U8, yes39f0a504a833U9, yes39f0a504a833U10, yes39f0a504a833U11, yes39f0a504a833U12, yes39f0a504a833U13, yes39f0a504a833U14, yes39f0a504a833U15, yes39f0a504a833U16, yes39f0a504a833U17, yes39f0a504a833U18, yes39f0a504a833U19, yes39f0a504a833U20]
theorem refuteExtra39f0a504a833 : localRefute wiresExtra39f0a504a833 25082033623 10 1 := by
  apply checkLocalSearch settingsExtra39f0a504a833 validExtra39f0a504a833
  exact splitSearch (roots := rootsExtra39f0a504a833) (depth := 7) [] [] (by decide +kernel)
    (by have h := all39f0a504a833B
        unfold child39f0a504a833B bool39f0a504a833B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all39f0a504a833U
        unfold child39f0a504a833U bool39f0a504a833U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
