import DataExtra63ad3c306535
import ChildExtra63ad3c306535B0
import ChildExtra63ad3c306535B32
import ChildExtra63ad3c306535U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all63ad3c306535B : (child63ad3c306535B).all bool63ad3c306535B = true := by
  rw [equal63ad3c306535B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes63ad3c306535B0, yes63ad3c306535B1, yes63ad3c306535B2, yes63ad3c306535B3, yes63ad3c306535B4, yes63ad3c306535B5, yes63ad3c306535B6, yes63ad3c306535B7, yes63ad3c306535B8, yes63ad3c306535B9, yes63ad3c306535B10, yes63ad3c306535B11, yes63ad3c306535B12, yes63ad3c306535B13, yes63ad3c306535B14, yes63ad3c306535B15, yes63ad3c306535B16, yes63ad3c306535B17, yes63ad3c306535B18, yes63ad3c306535B19, yes63ad3c306535B20, yes63ad3c306535B21, yes63ad3c306535B22, yes63ad3c306535B23, yes63ad3c306535B24, yes63ad3c306535B25, yes63ad3c306535B26, yes63ad3c306535B27, yes63ad3c306535B28, yes63ad3c306535B29, yes63ad3c306535B30, yes63ad3c306535B31, yes63ad3c306535B32, yes63ad3c306535B33, yes63ad3c306535B34, yes63ad3c306535B35, yes63ad3c306535B36, yes63ad3c306535B37, yes63ad3c306535B38, yes63ad3c306535B39, yes63ad3c306535B40, yes63ad3c306535B41, yes63ad3c306535B42, yes63ad3c306535B43, yes63ad3c306535B44, yes63ad3c306535B45, yes63ad3c306535B46]
private theorem all63ad3c306535U : (child63ad3c306535U).all bool63ad3c306535U = true := by
  rw [equal63ad3c306535U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes63ad3c306535U0, yes63ad3c306535U1, yes63ad3c306535U2, yes63ad3c306535U3, yes63ad3c306535U4, yes63ad3c306535U5, yes63ad3c306535U6, yes63ad3c306535U7, yes63ad3c306535U8, yes63ad3c306535U9]
theorem refuteExtra63ad3c306535 : localRefute wiresExtra63ad3c306535 988524218 10 1 := by
  apply checkLocalSearch settingsExtra63ad3c306535 validExtra63ad3c306535
  exact splitSearch (roots := rootsExtra63ad3c306535) (depth := 7) [] [] (by decide +kernel)
    (by have h := all63ad3c306535B
        unfold child63ad3c306535B bool63ad3c306535B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all63ad3c306535U
        unfold child63ad3c306535U bool63ad3c306535U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
