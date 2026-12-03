import DataExtraf31a81036d35
import ChildExtraf31a81036d35B0
import ChildExtraf31a81036d35B8
import ChildExtraf31a81036d35B16
import ChildExtraf31a81036d35B24
import ChildExtraf31a81036d35U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem allf31a81036d35B : (childf31a81036d35B).all boolf31a81036d35B = true := by
  rw [equalf31a81036d35B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesf31a81036d35B0, yesf31a81036d35B1, yesf31a81036d35B2, yesf31a81036d35B3, yesf31a81036d35B4, yesf31a81036d35B5, yesf31a81036d35B6, yesf31a81036d35B7, yesf31a81036d35B8, yesf31a81036d35B9, yesf31a81036d35B10, yesf31a81036d35B11, yesf31a81036d35B12, yesf31a81036d35B13, yesf31a81036d35B14, yesf31a81036d35B15, yesf31a81036d35B16, yesf31a81036d35B17, yesf31a81036d35B18, yesf31a81036d35B19, yesf31a81036d35B20, yesf31a81036d35B21, yesf31a81036d35B22, yesf31a81036d35B23, yesf31a81036d35B24, yesf31a81036d35B25, yesf31a81036d35B26, yesf31a81036d35B27, yesf31a81036d35B28, yesf31a81036d35B29]
private theorem allf31a81036d35U : (childf31a81036d35U).all boolf31a81036d35U = true := by
  rw [equalf31a81036d35U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesf31a81036d35U0, yesf31a81036d35U1, yesf31a81036d35U2, yesf31a81036d35U3, yesf31a81036d35U4, yesf31a81036d35U5, yesf31a81036d35U6]
theorem refuteExtraf31a81036d35 : localRefute wiresExtraf31a81036d35 24702186967 10 1 := by
  apply checkLocalSearch settingsExtraf31a81036d35 validExtraf31a81036d35
  exact splitSearch (roots := rootsExtraf31a81036d35) (depth := 7) [] [] (by decide +kernel)
    (by have h := allf31a81036d35B
        unfold childf31a81036d35B boolf31a81036d35B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := allf31a81036d35U
        unfold childf31a81036d35U boolf31a81036d35U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
