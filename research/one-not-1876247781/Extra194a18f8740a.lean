import DataExtra194a18f8740a
import ChildExtra194a18f8740aB0
import ChildExtra194a18f8740aU0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all194a18f8740aB : (child194a18f8740aB).all bool194a18f8740aB = true := by
  rw [equal194a18f8740aB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes194a18f8740aB0, yes194a18f8740aB1, yes194a18f8740aB2, yes194a18f8740aB3, yes194a18f8740aB4, yes194a18f8740aB5, yes194a18f8740aB6, yes194a18f8740aB7, yes194a18f8740aB8, yes194a18f8740aB9, yes194a18f8740aB10, yes194a18f8740aB11, yes194a18f8740aB12, yes194a18f8740aB13, yes194a18f8740aB14, yes194a18f8740aB15, yes194a18f8740aB16, yes194a18f8740aB17]
private theorem all194a18f8740aU : (child194a18f8740aU).all bool194a18f8740aU = true := by
  rw [equal194a18f8740aU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes194a18f8740aU0, yes194a18f8740aU1, yes194a18f8740aU2, yes194a18f8740aU3]
theorem refuteExtra194a18f8740a : localRefute wiresExtra194a18f8740a 1005567739 11 1 := by
  apply checkLocalSearch settingsExtra194a18f8740a validExtra194a18f8740a
  exact splitSearch (roots := rootsExtra194a18f8740a) (depth := 8) [] [] (by decide +kernel)
    (by have h := all194a18f8740aB
        unfold child194a18f8740aB bool194a18f8740aB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all194a18f8740aU
        unfold child194a18f8740aU bool194a18f8740aU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
