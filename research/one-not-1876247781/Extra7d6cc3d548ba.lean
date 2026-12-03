import DataExtra7d6cc3d548ba
import ChildExtra7d6cc3d548baB0
import ChildExtra7d6cc3d548baB32
import ChildExtra7d6cc3d548baU0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all7d6cc3d548baB : (child7d6cc3d548baB).all bool7d6cc3d548baB = true := by
  rw [equal7d6cc3d548baB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes7d6cc3d548baB0, yes7d6cc3d548baB1, yes7d6cc3d548baB2, yes7d6cc3d548baB3, yes7d6cc3d548baB4, yes7d6cc3d548baB5, yes7d6cc3d548baB6, yes7d6cc3d548baB7, yes7d6cc3d548baB8, yes7d6cc3d548baB9, yes7d6cc3d548baB10, yes7d6cc3d548baB11, yes7d6cc3d548baB12, yes7d6cc3d548baB13, yes7d6cc3d548baB14, yes7d6cc3d548baB15, yes7d6cc3d548baB16, yes7d6cc3d548baB17, yes7d6cc3d548baB18, yes7d6cc3d548baB19, yes7d6cc3d548baB20, yes7d6cc3d548baB21, yes7d6cc3d548baB22, yes7d6cc3d548baB23, yes7d6cc3d548baB24, yes7d6cc3d548baB25, yes7d6cc3d548baB26, yes7d6cc3d548baB27, yes7d6cc3d548baB28, yes7d6cc3d548baB29, yes7d6cc3d548baB30, yes7d6cc3d548baB31, yes7d6cc3d548baB32, yes7d6cc3d548baB33, yes7d6cc3d548baB34, yes7d6cc3d548baB35, yes7d6cc3d548baB36, yes7d6cc3d548baB37, yes7d6cc3d548baB38, yes7d6cc3d548baB39, yes7d6cc3d548baB40, yes7d6cc3d548baB41, yes7d6cc3d548baB42, yes7d6cc3d548baB43, yes7d6cc3d548baB44, yes7d6cc3d548baB45, yes7d6cc3d548baB46, yes7d6cc3d548baB47, yes7d6cc3d548baB48, yes7d6cc3d548baB49, yes7d6cc3d548baB50, yes7d6cc3d548baB51, yes7d6cc3d548baB52]
private theorem all7d6cc3d548baU : (child7d6cc3d548baU).all bool7d6cc3d548baU = true := by
  rw [equal7d6cc3d548baU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes7d6cc3d548baU0, yes7d6cc3d548baU1, yes7d6cc3d548baU2, yes7d6cc3d548baU3, yes7d6cc3d548baU4, yes7d6cc3d548baU5, yes7d6cc3d548baU6, yes7d6cc3d548baU7, yes7d6cc3d548baU8, yes7d6cc3d548baU9]
theorem refuteExtra7d6cc3d548ba : localRefute wiresExtra7d6cc3d548ba 31625172829 10 1 := by
  apply checkLocalSearch settingsExtra7d6cc3d548ba validExtra7d6cc3d548ba
  exact splitSearch (roots := rootsExtra7d6cc3d548ba) (depth := 7) [] [] (by decide +kernel)
    (by have h := all7d6cc3d548baB
        unfold child7d6cc3d548baB bool7d6cc3d548baB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all7d6cc3d548baU
        unfold child7d6cc3d548baU bool7d6cc3d548baU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
