import DataExtra56b3a6ace79e
import ChildExtra56b3a6ace79eB0
import ChildExtra56b3a6ace79eU0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all56b3a6ace79eB : (child56b3a6ace79eB).all bool56b3a6ace79eB = true := by
  rw [equal56b3a6ace79eB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes56b3a6ace79eB0, yes56b3a6ace79eB1, yes56b3a6ace79eB2, yes56b3a6ace79eB3, yes56b3a6ace79eB4, yes56b3a6ace79eB5, yes56b3a6ace79eB6, yes56b3a6ace79eB7, yes56b3a6ace79eB8, yes56b3a6ace79eB9, yes56b3a6ace79eB10, yes56b3a6ace79eB11, yes56b3a6ace79eB12, yes56b3a6ace79eB13, yes56b3a6ace79eB14, yes56b3a6ace79eB15, yes56b3a6ace79eB16, yes56b3a6ace79eB17, yes56b3a6ace79eB18, yes56b3a6ace79eB19]
private theorem all56b3a6ace79eU : (child56b3a6ace79eU).all bool56b3a6ace79eU = true := by
  rw [equal56b3a6ace79eU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes56b3a6ace79eU0, yes56b3a6ace79eU1, yes56b3a6ace79eU2, yes56b3a6ace79eU3, yes56b3a6ace79eU4, yes56b3a6ace79eU5, yes56b3a6ace79eU6]
theorem refuteExtra56b3a6ace79e : localRefute wiresExtra56b3a6ace79e 57811623232 10 1 := by
  apply checkLocalSearch settingsExtra56b3a6ace79e validExtra56b3a6ace79e
  exact splitSearch (roots := rootsExtra56b3a6ace79e) (depth := 7) [] [] (by decide +kernel)
    (by have h := all56b3a6ace79eB
        unfold child56b3a6ace79eB bool56b3a6ace79eB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all56b3a6ace79eU
        unfold child56b3a6ace79eU bool56b3a6ace79eU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
