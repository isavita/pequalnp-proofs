import SharpPartB0
import SharpPartB5
import SharpPartB10
import SharpPartB15
import SharpPartB20
import SharpPartB25
import SharpPartB30
import SharpPartB35
import SharpPartB40
import SharpPartB45
import SharpPartB50
import SharpPartB55
import SharpPartB60
import SharpPartB65
import SharpPartB70
import SharpPartB75
import SharpPartB80
import SharpPartB85
import SharpPartU0
import SharpPartU5
import SharpPartU10
import SharpPartU15

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem finishSharpB : binary_f18.all sharpTestB = true := by
  rw [equalSharpB]
  simp only [List.all_cons, List.all_nil, Bool.true_and, provedSharpB0, provedSharpB1, provedSharpB2, provedSharpB3, provedSharpB4, provedSharpB5, provedSharpB6, provedSharpB7, provedSharpB8, provedSharpB9, provedSharpB10, provedSharpB11, provedSharpB12, provedSharpB13, provedSharpB14, provedSharpB15, provedSharpB16, provedSharpB17, provedSharpB18, provedSharpB19, provedSharpB20, provedSharpB21, provedSharpB22, provedSharpB23, provedSharpB24, provedSharpB25, provedSharpB26, provedSharpB27, provedSharpB28, provedSharpB29, provedSharpB30, provedSharpB31, provedSharpB32, provedSharpB33, provedSharpB34, provedSharpB35, provedSharpB36, provedSharpB37, provedSharpB38, provedSharpB39, provedSharpB40, provedSharpB41, provedSharpB42, provedSharpB43, provedSharpB44, provedSharpB45, provedSharpB46, provedSharpB47, provedSharpB48, provedSharpB49, provedSharpB50, provedSharpB51, provedSharpB52, provedSharpB53, provedSharpB54, provedSharpB55, provedSharpB56, provedSharpB57, provedSharpB58, provedSharpB59, provedSharpB60, provedSharpB61, provedSharpB62, provedSharpB63, provedSharpB64, provedSharpB65, provedSharpB66, provedSharpB67, provedSharpB68, provedSharpB69, provedSharpB70, provedSharpB71, provedSharpB72, provedSharpB73, provedSharpB74, provedSharpB75, provedSharpB76, provedSharpB77, provedSharpB78, provedSharpB79, provedSharpB80, provedSharpB81, provedSharpB82, provedSharpB83, provedSharpB84, provedSharpB85]
private theorem finishSharpU : unary_f18.all sharpTestU = true := by
  rw [equalSharpU]
  simp only [List.all_cons, List.all_nil, Bool.true_and, provedSharpU0, provedSharpU1, provedSharpU2, provedSharpU3, provedSharpU4, provedSharpU5, provedSharpU6, provedSharpU7, provedSharpU8, provedSharpU9, provedSharpU10, provedSharpU11, provedSharpU12, provedSharpU13, provedSharpU14, provedSharpU15, provedSharpU16, provedSharpU17, provedSharpU18]
theorem cert_f18 : localRefute basis_f18 58888252854 10 1 := by
  apply checkLocalSearch config_f18 valid_f18
  exact splitSearch (roots := states_f18) (depth := 7) [] [] (by decide +kernel)
    (by have x := finishSharpB
        unfold binary_f18 sharpTestB at x
        simp only [PieceProofs, List.drop_zero]
        exact x)
    (by have x := finishSharpU
        unfold unary_f18 sharpTestU at x
        simp only [PieceProofs, List.drop_zero]
        exact x)
end PEqualNP.Outside.V_meta_124687__k15
