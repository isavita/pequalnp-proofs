import DataExtracb6efe18753b
import ChildExtracb6efe18753bB0
import ChildExtracb6efe18753bU0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem allcb6efe18753bB : (childcb6efe18753bB).all boolcb6efe18753bB = true := by
  rw [equalcb6efe18753bB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yescb6efe18753bB0, yescb6efe18753bB1, yescb6efe18753bB2, yescb6efe18753bB3, yescb6efe18753bB4, yescb6efe18753bB5, yescb6efe18753bB6, yescb6efe18753bB7, yescb6efe18753bB8, yescb6efe18753bB9, yescb6efe18753bB10, yescb6efe18753bB11, yescb6efe18753bB12, yescb6efe18753bB13, yescb6efe18753bB14, yescb6efe18753bB15, yescb6efe18753bB16, yescb6efe18753bB17, yescb6efe18753bB18, yescb6efe18753bB19]
private theorem allcb6efe18753bU : (childcb6efe18753bU).all boolcb6efe18753bU = true := by
  rw [equalcb6efe18753bU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yescb6efe18753bU0, yescb6efe18753bU1, yescb6efe18753bU2, yescb6efe18753bU3, yescb6efe18753bU4, yescb6efe18753bU5]
theorem refuteExtracb6efe18753b : localRefute wiresExtracb6efe18753b 55629843699 10 1 := by
  apply checkLocalSearch settingsExtracb6efe18753b validExtracb6efe18753b
  exact splitSearch (roots := rootsExtracb6efe18753b) (depth := 7) [] [] (by decide +kernel)
    (by have h := allcb6efe18753bB
        unfold childcb6efe18753bB boolcb6efe18753bB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := allcb6efe18753bU
        unfold childcb6efe18753bU boolcb6efe18753bU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
