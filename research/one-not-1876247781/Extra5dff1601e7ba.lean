import DataExtra5dff1601e7ba
import ChildExtra5dff1601e7baB0
import ChildExtra5dff1601e7baB32
import ChildExtra5dff1601e7baB64
import ChildExtra5dff1601e7baU0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all5dff1601e7baB : (child5dff1601e7baB).all bool5dff1601e7baB = true := by
  rw [equal5dff1601e7baB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes5dff1601e7baB0, yes5dff1601e7baB1, yes5dff1601e7baB2, yes5dff1601e7baB3, yes5dff1601e7baB4, yes5dff1601e7baB5, yes5dff1601e7baB6, yes5dff1601e7baB7, yes5dff1601e7baB8, yes5dff1601e7baB9, yes5dff1601e7baB10, yes5dff1601e7baB11, yes5dff1601e7baB12, yes5dff1601e7baB13, yes5dff1601e7baB14, yes5dff1601e7baB15, yes5dff1601e7baB16, yes5dff1601e7baB17, yes5dff1601e7baB18, yes5dff1601e7baB19, yes5dff1601e7baB20, yes5dff1601e7baB21, yes5dff1601e7baB22, yes5dff1601e7baB23, yes5dff1601e7baB24, yes5dff1601e7baB25, yes5dff1601e7baB26, yes5dff1601e7baB27, yes5dff1601e7baB28, yes5dff1601e7baB29, yes5dff1601e7baB30, yes5dff1601e7baB31, yes5dff1601e7baB32, yes5dff1601e7baB33, yes5dff1601e7baB34, yes5dff1601e7baB35, yes5dff1601e7baB36, yes5dff1601e7baB37, yes5dff1601e7baB38, yes5dff1601e7baB39, yes5dff1601e7baB40, yes5dff1601e7baB41, yes5dff1601e7baB42, yes5dff1601e7baB43, yes5dff1601e7baB44, yes5dff1601e7baB45, yes5dff1601e7baB46, yes5dff1601e7baB47, yes5dff1601e7baB48, yes5dff1601e7baB49, yes5dff1601e7baB50, yes5dff1601e7baB51, yes5dff1601e7baB52, yes5dff1601e7baB53, yes5dff1601e7baB54, yes5dff1601e7baB55, yes5dff1601e7baB56, yes5dff1601e7baB57, yes5dff1601e7baB58, yes5dff1601e7baB59, yes5dff1601e7baB60, yes5dff1601e7baB61, yes5dff1601e7baB62, yes5dff1601e7baB63, yes5dff1601e7baB64, yes5dff1601e7baB65, yes5dff1601e7baB66, yes5dff1601e7baB67]
private theorem all5dff1601e7baU : (child5dff1601e7baU).all bool5dff1601e7baU = true := by
  rw [equal5dff1601e7baU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes5dff1601e7baU0, yes5dff1601e7baU1, yes5dff1601e7baU2, yes5dff1601e7baU3, yes5dff1601e7baU4, yes5dff1601e7baU5, yes5dff1601e7baU6, yes5dff1601e7baU7, yes5dff1601e7baU8, yes5dff1601e7baU9, yes5dff1601e7baU10, yes5dff1601e7baU11, yes5dff1601e7baU12, yes5dff1601e7baU13]
theorem refuteExtra5dff1601e7ba : localRefute wiresExtra5dff1601e7ba 8255455 10 1 := by
  apply checkLocalSearch settingsExtra5dff1601e7ba validExtra5dff1601e7ba
  exact splitSearch (roots := rootsExtra5dff1601e7ba) (depth := 7) [] [] (by decide +kernel)
    (by have h := all5dff1601e7baB
        unfold child5dff1601e7baB bool5dff1601e7baB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all5dff1601e7baU
        unfold child5dff1601e7baU bool5dff1601e7baU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
