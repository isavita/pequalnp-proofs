import DataExtra085cab83edd2
import ChildExtra085cab83edd2B0
import ChildExtra085cab83edd2U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all085cab83edd2B : (child085cab83edd2B).all bool085cab83edd2B = true := by
  rw [equal085cab83edd2B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes085cab83edd2B0, yes085cab83edd2B1, yes085cab83edd2B2, yes085cab83edd2B3, yes085cab83edd2B4, yes085cab83edd2B5, yes085cab83edd2B6, yes085cab83edd2B7, yes085cab83edd2B8, yes085cab83edd2B9, yes085cab83edd2B10, yes085cab83edd2B11, yes085cab83edd2B12, yes085cab83edd2B13, yes085cab83edd2B14, yes085cab83edd2B15, yes085cab83edd2B16, yes085cab83edd2B17, yes085cab83edd2B18, yes085cab83edd2B19, yes085cab83edd2B20, yes085cab83edd2B21, yes085cab83edd2B22]
private theorem all085cab83edd2U : (child085cab83edd2U).all bool085cab83edd2U = true := by
  rw [equal085cab83edd2U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes085cab83edd2U0, yes085cab83edd2U1, yes085cab83edd2U2, yes085cab83edd2U3, yes085cab83edd2U4, yes085cab83edd2U5, yes085cab83edd2U6]
theorem refuteExtra085cab83edd2 : localRefute wiresExtra085cab83edd2 59978772535 10 1 := by
  apply checkLocalSearch settingsExtra085cab83edd2 validExtra085cab83edd2
  exact splitSearch (roots := rootsExtra085cab83edd2) (depth := 7) [] [] (by decide +kernel)
    (by have h := all085cab83edd2B
        unfold child085cab83edd2B bool085cab83edd2B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all085cab83edd2U
        unfold child085cab83edd2U bool085cab83edd2U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
