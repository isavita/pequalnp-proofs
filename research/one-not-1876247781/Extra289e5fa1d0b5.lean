import DataExtra289e5fa1d0b5
import ChildExtra289e5fa1d0b5B0
import ChildExtra289e5fa1d0b5B8
import ChildExtra289e5fa1d0b5B16
import ChildExtra289e5fa1d0b5B24
import ChildExtra289e5fa1d0b5B32
import ChildExtra289e5fa1d0b5B40
import ChildExtra289e5fa1d0b5B48
import ChildExtra289e5fa1d0b5U0
import ChildExtra289e5fa1d0b5U8

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all289e5fa1d0b5B : (child289e5fa1d0b5B).all bool289e5fa1d0b5B = true := by
  rw [equal289e5fa1d0b5B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes289e5fa1d0b5B0, yes289e5fa1d0b5B1, yes289e5fa1d0b5B2, yes289e5fa1d0b5B3, yes289e5fa1d0b5B4, yes289e5fa1d0b5B5, yes289e5fa1d0b5B6, yes289e5fa1d0b5B7, yes289e5fa1d0b5B8, yes289e5fa1d0b5B9, yes289e5fa1d0b5B10, yes289e5fa1d0b5B11, yes289e5fa1d0b5B12, yes289e5fa1d0b5B13, yes289e5fa1d0b5B14, yes289e5fa1d0b5B15, yes289e5fa1d0b5B16, yes289e5fa1d0b5B17, yes289e5fa1d0b5B18, yes289e5fa1d0b5B19, yes289e5fa1d0b5B20, yes289e5fa1d0b5B21, yes289e5fa1d0b5B22, yes289e5fa1d0b5B23, yes289e5fa1d0b5B24, yes289e5fa1d0b5B25, yes289e5fa1d0b5B26, yes289e5fa1d0b5B27, yes289e5fa1d0b5B28, yes289e5fa1d0b5B29, yes289e5fa1d0b5B30, yes289e5fa1d0b5B31, yes289e5fa1d0b5B32, yes289e5fa1d0b5B33, yes289e5fa1d0b5B34, yes289e5fa1d0b5B35, yes289e5fa1d0b5B36, yes289e5fa1d0b5B37, yes289e5fa1d0b5B38, yes289e5fa1d0b5B39, yes289e5fa1d0b5B40, yes289e5fa1d0b5B41, yes289e5fa1d0b5B42, yes289e5fa1d0b5B43, yes289e5fa1d0b5B44, yes289e5fa1d0b5B45, yes289e5fa1d0b5B46, yes289e5fa1d0b5B47, yes289e5fa1d0b5B48, yes289e5fa1d0b5B49, yes289e5fa1d0b5B50, yes289e5fa1d0b5B51, yes289e5fa1d0b5B52, yes289e5fa1d0b5B53, yes289e5fa1d0b5B54]
private theorem all289e5fa1d0b5U : (child289e5fa1d0b5U).all bool289e5fa1d0b5U = true := by
  rw [equal289e5fa1d0b5U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes289e5fa1d0b5U0, yes289e5fa1d0b5U1, yes289e5fa1d0b5U2, yes289e5fa1d0b5U3, yes289e5fa1d0b5U4, yes289e5fa1d0b5U5, yes289e5fa1d0b5U6, yes289e5fa1d0b5U7, yes289e5fa1d0b5U8, yes289e5fa1d0b5U9, yes289e5fa1d0b5U10, yes289e5fa1d0b5U11]
theorem refuteExtra289e5fa1d0b5 : localRefute wiresExtra289e5fa1d0b5 14646775 10 1 := by
  apply checkLocalSearch settingsExtra289e5fa1d0b5 validExtra289e5fa1d0b5
  exact splitSearch (roots := rootsExtra289e5fa1d0b5) (depth := 7) [] [] (by decide +kernel)
    (by have h := all289e5fa1d0b5B
        unfold child289e5fa1d0b5B bool289e5fa1d0b5B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all289e5fa1d0b5U
        unfold child289e5fa1d0b5U bool289e5fa1d0b5U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
