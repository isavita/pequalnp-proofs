import DataExtra10be69aa6026
import ChildExtra10be69aa6026B0
import ChildExtra10be69aa6026U0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all10be69aa6026B : (child10be69aa6026B).all bool10be69aa6026B = true := by
  rw [equal10be69aa6026B]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes10be69aa6026B0, yes10be69aa6026B1, yes10be69aa6026B2, yes10be69aa6026B3, yes10be69aa6026B4, yes10be69aa6026B5, yes10be69aa6026B6, yes10be69aa6026B7, yes10be69aa6026B8, yes10be69aa6026B9, yes10be69aa6026B10, yes10be69aa6026B11, yes10be69aa6026B12, yes10be69aa6026B13, yes10be69aa6026B14, yes10be69aa6026B15, yes10be69aa6026B16, yes10be69aa6026B17, yes10be69aa6026B18, yes10be69aa6026B19, yes10be69aa6026B20, yes10be69aa6026B21, yes10be69aa6026B22, yes10be69aa6026B23, yes10be69aa6026B24, yes10be69aa6026B25]
private theorem all10be69aa6026U : (child10be69aa6026U).all bool10be69aa6026U = true := by
  rw [equal10be69aa6026U]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes10be69aa6026U0, yes10be69aa6026U1, yes10be69aa6026U2, yes10be69aa6026U3, yes10be69aa6026U4, yes10be69aa6026U5, yes10be69aa6026U6]
theorem refuteExtra10be69aa6026 : localRefute wiresExtra10be69aa6026 32723437470 10 1 := by
  apply checkLocalSearch settingsExtra10be69aa6026 validExtra10be69aa6026
  exact splitSearch (roots := rootsExtra10be69aa6026) (depth := 7) [] [] (by decide +kernel)
    (by have h := all10be69aa6026B
        unfold child10be69aa6026B bool10be69aa6026B at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all10be69aa6026U
        unfold child10be69aa6026U bool10be69aa6026U at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
