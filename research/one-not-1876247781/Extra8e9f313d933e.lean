import DataExtra8e9f313d933e
import ChildExtra8e9f313d933eB0
import ChildExtra8e9f313d933eB8
import ChildExtra8e9f313d933eB16
import ChildExtra8e9f313d933eB24
import ChildExtra8e9f313d933eB32
import ChildExtra8e9f313d933eB40
import ChildExtra8e9f313d933eB48
import ChildExtra8e9f313d933eB56
import ChildExtra8e9f313d933eB64
import ChildExtra8e9f313d933eB72
import ChildExtra8e9f313d933eU0
import ChildExtra8e9f313d933eU8
import ChildExtra8e9f313d933eU16

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all8e9f313d933eB : (child8e9f313d933eB).all bool8e9f313d933eB = true := by
  rw [equal8e9f313d933eB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes8e9f313d933eB0, yes8e9f313d933eB1, yes8e9f313d933eB2, yes8e9f313d933eB3, yes8e9f313d933eB4, yes8e9f313d933eB5, yes8e9f313d933eB6, yes8e9f313d933eB7, yes8e9f313d933eB8, yes8e9f313d933eB9, yes8e9f313d933eB10, yes8e9f313d933eB11, yes8e9f313d933eB12, yes8e9f313d933eB13, yes8e9f313d933eB14, yes8e9f313d933eB15, yes8e9f313d933eB16, yes8e9f313d933eB17, yes8e9f313d933eB18, yes8e9f313d933eB19, yes8e9f313d933eB20, yes8e9f313d933eB21, yes8e9f313d933eB22, yes8e9f313d933eB23, yes8e9f313d933eB24, yes8e9f313d933eB25, yes8e9f313d933eB26, yes8e9f313d933eB27, yes8e9f313d933eB28, yes8e9f313d933eB29, yes8e9f313d933eB30, yes8e9f313d933eB31, yes8e9f313d933eB32, yes8e9f313d933eB33, yes8e9f313d933eB34, yes8e9f313d933eB35, yes8e9f313d933eB36, yes8e9f313d933eB37, yes8e9f313d933eB38, yes8e9f313d933eB39, yes8e9f313d933eB40, yes8e9f313d933eB41, yes8e9f313d933eB42, yes8e9f313d933eB43, yes8e9f313d933eB44, yes8e9f313d933eB45, yes8e9f313d933eB46, yes8e9f313d933eB47, yes8e9f313d933eB48, yes8e9f313d933eB49, yes8e9f313d933eB50, yes8e9f313d933eB51, yes8e9f313d933eB52, yes8e9f313d933eB53, yes8e9f313d933eB54, yes8e9f313d933eB55, yes8e9f313d933eB56, yes8e9f313d933eB57, yes8e9f313d933eB58, yes8e9f313d933eB59, yes8e9f313d933eB60, yes8e9f313d933eB61, yes8e9f313d933eB62, yes8e9f313d933eB63, yes8e9f313d933eB64, yes8e9f313d933eB65, yes8e9f313d933eB66, yes8e9f313d933eB67, yes8e9f313d933eB68, yes8e9f313d933eB69, yes8e9f313d933eB70, yes8e9f313d933eB71, yes8e9f313d933eB72]
private theorem all8e9f313d933eU : (child8e9f313d933eU).all bool8e9f313d933eU = true := by
  rw [equal8e9f313d933eU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes8e9f313d933eU0, yes8e9f313d933eU1, yes8e9f313d933eU2, yes8e9f313d933eU3, yes8e9f313d933eU4, yes8e9f313d933eU5, yes8e9f313d933eU6, yes8e9f313d933eU7, yes8e9f313d933eU8, yes8e9f313d933eU9, yes8e9f313d933eU10, yes8e9f313d933eU11, yes8e9f313d933eU12, yes8e9f313d933eU13, yes8e9f313d933eU14, yes8e9f313d933eU15, yes8e9f313d933eU16, yes8e9f313d933eU17, yes8e9f313d933eU18, yes8e9f313d933eU19]
theorem refuteExtra8e9f313d933e : localRefute wiresExtra8e9f313d933e 31625172829 10 1 := by
  apply checkLocalSearch settingsExtra8e9f313d933e validExtra8e9f313d933e
  exact splitSearch (roots := rootsExtra8e9f313d933e) (depth := 7) [] [] (by decide +kernel)
    (by have h := all8e9f313d933eB
        unfold child8e9f313d933eB bool8e9f313d933eB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all8e9f313d933eU
        unfold child8e9f313d933eU bool8e9f313d933eU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
