import DataExtraecd11cd8b612
import ChildExtraecd11cd8b612B0
import ChildExtraecd11cd8b612B32
import ChildExtraecd11cd8b612U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem allecd11cd8b612B : (childecd11cd8b612B).all boolecd11cd8b612B = true := by
  rw [equalecd11cd8b612B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesecd11cd8b612B0, yesecd11cd8b612B1, yesecd11cd8b612B2, yesecd11cd8b612B3, yesecd11cd8b612B4, yesecd11cd8b612B5, yesecd11cd8b612B6, yesecd11cd8b612B7, yesecd11cd8b612B8, yesecd11cd8b612B9, yesecd11cd8b612B10, yesecd11cd8b612B11, yesecd11cd8b612B12, yesecd11cd8b612B13, yesecd11cd8b612B14, yesecd11cd8b612B15, yesecd11cd8b612B16, yesecd11cd8b612B17, yesecd11cd8b612B18, yesecd11cd8b612B19, yesecd11cd8b612B20, yesecd11cd8b612B21, yesecd11cd8b612B22, yesecd11cd8b612B23, yesecd11cd8b612B24, yesecd11cd8b612B25, yesecd11cd8b612B26, yesecd11cd8b612B27, yesecd11cd8b612B28, yesecd11cd8b612B29, yesecd11cd8b612B30, yesecd11cd8b612B31, yesecd11cd8b612B32, yesecd11cd8b612B33, yesecd11cd8b612B34, yesecd11cd8b612B35, yesecd11cd8b612B36, yesecd11cd8b612B37, yesecd11cd8b612B38, yesecd11cd8b612B39, yesecd11cd8b612B40, yesecd11cd8b612B41, yesecd11cd8b612B42, yesecd11cd8b612B43, yesecd11cd8b612B44, yesecd11cd8b612B45, yesecd11cd8b612B46, yesecd11cd8b612B47, yesecd11cd8b612B48, yesecd11cd8b612B49, yesecd11cd8b612B50, yesecd11cd8b612B51, yesecd11cd8b612B52, yesecd11cd8b612B53]
private theorem allecd11cd8b612U : (childecd11cd8b612U).all boolecd11cd8b612U = true := by
  rw [equalecd11cd8b612U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesecd11cd8b612U0, yesecd11cd8b612U1, yesecd11cd8b612U2, yesecd11cd8b612U3, yesecd11cd8b612U4, yesecd11cd8b612U5, yesecd11cd8b612U6, yesecd11cd8b612U7, yesecd11cd8b612U8, yesecd11cd8b612U9, yesecd11cd8b612U10, yesecd11cd8b612U11]
theorem refuteExtraecd11cd8b612 : localRefute wiresExtraecd11cd8b612 63351013115 10 1 := by
  apply checkLocalSearch settingsExtraecd11cd8b612 validExtraecd11cd8b612
  exact splitSearch (roots := rootsExtraecd11cd8b612) (depth := 7) [] [] (by decide +kernel)
    (by have h := allecd11cd8b612B
        unfold childecd11cd8b612B boolecd11cd8b612B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := allecd11cd8b612U
        unfold childecd11cd8b612U boolecd11cd8b612U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
