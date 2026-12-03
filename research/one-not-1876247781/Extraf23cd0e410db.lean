import DataExtraf23cd0e410db
import ChildExtraf23cd0e410dbB0
import ChildExtraf23cd0e410dbB32
import ChildExtraf23cd0e410dbB64
import ChildExtraf23cd0e410dbU0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem allf23cd0e410dbB : (childf23cd0e410dbB).all boolf23cd0e410dbB = true := by
  rw [equalf23cd0e410dbB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesf23cd0e410dbB0, yesf23cd0e410dbB1, yesf23cd0e410dbB2, yesf23cd0e410dbB3, yesf23cd0e410dbB4, yesf23cd0e410dbB5, yesf23cd0e410dbB6, yesf23cd0e410dbB7, yesf23cd0e410dbB8, yesf23cd0e410dbB9, yesf23cd0e410dbB10, yesf23cd0e410dbB11, yesf23cd0e410dbB12, yesf23cd0e410dbB13, yesf23cd0e410dbB14, yesf23cd0e410dbB15, yesf23cd0e410dbB16, yesf23cd0e410dbB17, yesf23cd0e410dbB18, yesf23cd0e410dbB19, yesf23cd0e410dbB20, yesf23cd0e410dbB21, yesf23cd0e410dbB22, yesf23cd0e410dbB23, yesf23cd0e410dbB24, yesf23cd0e410dbB25, yesf23cd0e410dbB26, yesf23cd0e410dbB27, yesf23cd0e410dbB28, yesf23cd0e410dbB29, yesf23cd0e410dbB30, yesf23cd0e410dbB31, yesf23cd0e410dbB32, yesf23cd0e410dbB33, yesf23cd0e410dbB34, yesf23cd0e410dbB35, yesf23cd0e410dbB36, yesf23cd0e410dbB37, yesf23cd0e410dbB38, yesf23cd0e410dbB39, yesf23cd0e410dbB40, yesf23cd0e410dbB41, yesf23cd0e410dbB42, yesf23cd0e410dbB43, yesf23cd0e410dbB44, yesf23cd0e410dbB45, yesf23cd0e410dbB46, yesf23cd0e410dbB47, yesf23cd0e410dbB48, yesf23cd0e410dbB49, yesf23cd0e410dbB50, yesf23cd0e410dbB51, yesf23cd0e410dbB52, yesf23cd0e410dbB53, yesf23cd0e410dbB54, yesf23cd0e410dbB55, yesf23cd0e410dbB56, yesf23cd0e410dbB57, yesf23cd0e410dbB58, yesf23cd0e410dbB59, yesf23cd0e410dbB60, yesf23cd0e410dbB61, yesf23cd0e410dbB62, yesf23cd0e410dbB63, yesf23cd0e410dbB64, yesf23cd0e410dbB65, yesf23cd0e410dbB66, yesf23cd0e410dbB67]
private theorem allf23cd0e410dbU : (childf23cd0e410dbU).all boolf23cd0e410dbU = true := by
  rw [equalf23cd0e410dbU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yesf23cd0e410dbU0, yesf23cd0e410dbU1, yesf23cd0e410dbU2, yesf23cd0e410dbU3, yesf23cd0e410dbU4, yesf23cd0e410dbU5, yesf23cd0e410dbU6, yesf23cd0e410dbU7, yesf23cd0e410dbU8, yesf23cd0e410dbU9, yesf23cd0e410dbU10, yesf23cd0e410dbU11, yesf23cd0e410dbU12, yesf23cd0e410dbU13, yesf23cd0e410dbU14]
theorem refuteExtraf23cd0e410db : localRefute wiresExtraf23cd0e410db 33814218688 10 1 := by
  apply checkLocalSearch settingsExtraf23cd0e410db validExtraf23cd0e410db
  exact splitSearch (roots := rootsExtraf23cd0e410db) (depth := 7) [] [] (by decide +kernel)
    (by have h := allf23cd0e410dbB
        unfold childf23cd0e410dbB boolf23cd0e410dbB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := allf23cd0e410dbU
        unfold childf23cd0e410dbU boolf23cd0e410dbU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
