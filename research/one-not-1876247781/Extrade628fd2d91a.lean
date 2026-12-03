import DataExtrade628fd2d91a
import ChildExtrade628fd2d91aB0
import ChildExtrade628fd2d91aU0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem allde628fd2d91aB : (childde628fd2d91aB).all boolde628fd2d91aB = true := by
  rw [equalde628fd2d91aB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesde628fd2d91aB0, yesde628fd2d91aB1, yesde628fd2d91aB2, yesde628fd2d91aB3, yesde628fd2d91aB4, yesde628fd2d91aB5, yesde628fd2d91aB6, yesde628fd2d91aB7, yesde628fd2d91aB8, yesde628fd2d91aB9, yesde628fd2d91aB10, yesde628fd2d91aB11, yesde628fd2d91aB12, yesde628fd2d91aB13, yesde628fd2d91aB14, yesde628fd2d91aB15, yesde628fd2d91aB16, yesde628fd2d91aB17, yesde628fd2d91aB18, yesde628fd2d91aB19, yesde628fd2d91aB20, yesde628fd2d91aB21, yesde628fd2d91aB22, yesde628fd2d91aB23, yesde628fd2d91aB24, yesde628fd2d91aB25, yesde628fd2d91aB26, yesde628fd2d91aB27, yesde628fd2d91aB28, yesde628fd2d91aB29, yesde628fd2d91aB30]
private theorem allde628fd2d91aU : (childde628fd2d91aU).all boolde628fd2d91aU = true := by
  rw [equalde628fd2d91aU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesde628fd2d91aU0, yesde628fd2d91aU1, yesde628fd2d91aU2, yesde628fd2d91aU3, yesde628fd2d91aU4, yesde628fd2d91aU5, yesde628fd2d91aU6, yesde628fd2d91aU7]
theorem refuteExtrade628fd2d91a : localRefute wiresExtrade628fd2d91a 55630052544 10 1 := by
  apply checkLocalSearch settingsExtrade628fd2d91a validExtrade628fd2d91a
  exact splitSearch (roots := rootsExtrade628fd2d91a) (depth := 7) [] [] (by decide +kernel)
    (by have h := allde628fd2d91aB
        unfold childde628fd2d91aB boolde628fd2d91aB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := allde628fd2d91aU
        unfold childde628fd2d91aU boolde628fd2d91aU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
