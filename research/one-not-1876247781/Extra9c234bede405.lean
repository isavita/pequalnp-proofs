import DataExtra9c234bede405
import ChildExtra9c234bede405B0
import ChildExtra9c234bede405B32
import ChildExtra9c234bede405U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all9c234bede405B : (child9c234bede405B).all bool9c234bede405B = true := by
  rw [equal9c234bede405B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes9c234bede405B0, yes9c234bede405B1, yes9c234bede405B2, yes9c234bede405B3, yes9c234bede405B4, yes9c234bede405B5, yes9c234bede405B6, yes9c234bede405B7, yes9c234bede405B8, yes9c234bede405B9, yes9c234bede405B10, yes9c234bede405B11, yes9c234bede405B12, yes9c234bede405B13, yes9c234bede405B14, yes9c234bede405B15, yes9c234bede405B16, yes9c234bede405B17, yes9c234bede405B18, yes9c234bede405B19, yes9c234bede405B20, yes9c234bede405B21, yes9c234bede405B22, yes9c234bede405B23, yes9c234bede405B24, yes9c234bede405B25, yes9c234bede405B26, yes9c234bede405B27, yes9c234bede405B28, yes9c234bede405B29, yes9c234bede405B30, yes9c234bede405B31, yes9c234bede405B32]
private theorem all9c234bede405U : (child9c234bede405U).all bool9c234bede405U = true := by
  rw [equal9c234bede405U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes9c234bede405U0, yes9c234bede405U1, yes9c234bede405U2, yes9c234bede405U3, yes9c234bede405U4, yes9c234bede405U5, yes9c234bede405U6, yes9c234bede405U7]
theorem refuteExtra9c234bede405 : localRefute wiresExtra9c234bede405 494262109 10 1 := by
  apply checkLocalSearch settingsExtra9c234bede405 validExtra9c234bede405
  exact splitSearch (roots := rootsExtra9c234bede405) (depth := 7) [] [] (by decide +kernel)
    (by have h := all9c234bede405B
        unfold child9c234bede405B bool9c234bede405B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all9c234bede405U
        unfold child9c234bede405U bool9c234bede405U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
