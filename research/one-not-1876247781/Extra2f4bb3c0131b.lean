import DataExtra2f4bb3c0131b
import ChildExtra2f4bb3c0131bB0
import ChildExtra2f4bb3c0131bB8
import ChildExtra2f4bb3c0131bB16
import ChildExtra2f4bb3c0131bB24
import ChildExtra2f4bb3c0131bB32
import ChildExtra2f4bb3c0131bU0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all2f4bb3c0131bB : (child2f4bb3c0131bB).all bool2f4bb3c0131bB = true := by
  rw [equal2f4bb3c0131bB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes2f4bb3c0131bB0, yes2f4bb3c0131bB1, yes2f4bb3c0131bB2, yes2f4bb3c0131bB3, yes2f4bb3c0131bB4, yes2f4bb3c0131bB5, yes2f4bb3c0131bB6, yes2f4bb3c0131bB7, yes2f4bb3c0131bB8, yes2f4bb3c0131bB9, yes2f4bb3c0131bB10, yes2f4bb3c0131bB11, yes2f4bb3c0131bB12, yes2f4bb3c0131bB13, yes2f4bb3c0131bB14, yes2f4bb3c0131bB15, yes2f4bb3c0131bB16, yes2f4bb3c0131bB17, yes2f4bb3c0131bB18, yes2f4bb3c0131bB19, yes2f4bb3c0131bB20, yes2f4bb3c0131bB21, yes2f4bb3c0131bB22, yes2f4bb3c0131bB23, yes2f4bb3c0131bB24, yes2f4bb3c0131bB25, yes2f4bb3c0131bB26, yes2f4bb3c0131bB27, yes2f4bb3c0131bB28, yes2f4bb3c0131bB29, yes2f4bb3c0131bB30, yes2f4bb3c0131bB31, yes2f4bb3c0131bB32, yes2f4bb3c0131bB33, yes2f4bb3c0131bB34]
private theorem all2f4bb3c0131bU : (child2f4bb3c0131bU).all bool2f4bb3c0131bU = true := by
  rw [equal2f4bb3c0131bU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes2f4bb3c0131bU0, yes2f4bb3c0131bU1, yes2f4bb3c0131bU2, yes2f4bb3c0131bU3, yes2f4bb3c0131bU4, yes2f4bb3c0131bU5, yes2f4bb3c0131bU6, yes2f4bb3c0131bU7]
theorem refuteExtra2f4bb3c0131b : localRefute wiresExtra2f4bb3c0131b 31625172829 10 1 := by
  apply checkLocalSearch settingsExtra2f4bb3c0131b validExtra2f4bb3c0131b
  exact splitSearch (roots := rootsExtra2f4bb3c0131b) (depth := 7) [] [] (by decide +kernel)
    (by have h := all2f4bb3c0131bB
        unfold child2f4bb3c0131bB bool2f4bb3c0131bB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all2f4bb3c0131bU
        unfold child2f4bb3c0131bU bool2f4bb3c0131bU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
