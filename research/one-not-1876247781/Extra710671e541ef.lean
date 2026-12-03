import DataExtra710671e541ef
import ChildExtra710671e541efB0
import ChildExtra710671e541efU0

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all710671e541efB : (child710671e541efB).all bool710671e541efB = true := by
  rw [equal710671e541efB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes710671e541efB0, yes710671e541efB1, yes710671e541efB2, yes710671e541efB3, yes710671e541efB4, yes710671e541efB5, yes710671e541efB6, yes710671e541efB7, yes710671e541efB8, yes710671e541efB9, yes710671e541efB10, yes710671e541efB11, yes710671e541efB12, yes710671e541efB13, yes710671e541efB14, yes710671e541efB15, yes710671e541efB16, yes710671e541efB17, yes710671e541efB18, yes710671e541efB19, yes710671e541efB20, yes710671e541efB21, yes710671e541efB22, yes710671e541efB23, yes710671e541efB24, yes710671e541efB25, yes710671e541efB26, yes710671e541efB27, yes710671e541efB28, yes710671e541efB29]
private theorem all710671e541efU : (child710671e541efU).all bool710671e541efU = true := by
  rw [equal710671e541efU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, yes710671e541efU0, yes710671e541efU1, yes710671e541efU2, yes710671e541efU3, yes710671e541efU4, yes710671e541efU5, yes710671e541efU6]
theorem refuteExtra710671e541ef : localRefute wiresExtra710671e541ef 50466061295 10 1 := by
  apply checkLocalSearch settingsExtra710671e541ef validExtra710671e541ef
  exact splitSearch (roots := rootsExtra710671e541ef) (depth := 7) [] [] (by decide +kernel)
    (by have h := all710671e541efB
        unfold child710671e541efB bool710671e541efB at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
    (by have h := all710671e541efU
        unfold child710671e541efU bool710671e541efU at h
        simp only [PieceProofs, List.drop_zero]
        exact h)
end PEqualNP.Outside.V_meta_124687__k15
