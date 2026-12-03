import Assemble11
import LiteralCases
import SplitRoot
import States11x503
import Leaf11x503B0
import Leaf11x503B6
import Leaf11x503B12
import Leaf11x503B18
import Leaf11x503B24
import Leaf11x503B30
import Leaf11x503B36
import Leaf11x503B42
import Leaf11x503U0
import Leaf11x503U6

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem all11x503B : group11x503B.all pred11x503B = true :=
  checkedCases pred11x503B agree11x503B (ball_cons yes11x503B0 (ball_cons yes11x503B1 (ball_cons yes11x503B2 (ball_cons yes11x503B3 (ball_cons yes11x503B4 (ball_cons yes11x503B5 (ball_cons yes11x503B6 (ball_cons yes11x503B7 (ball_cons yes11x503B8 (ball_cons yes11x503B9 (ball_cons yes11x503B10 (ball_cons yes11x503B11 (ball_cons yes11x503B12 (ball_cons yes11x503B13 (ball_cons yes11x503B14 (ball_cons yes11x503B15 (ball_cons yes11x503B16 (ball_cons yes11x503B17 (ball_cons yes11x503B18 (ball_cons yes11x503B19 (ball_cons yes11x503B20 (ball_cons yes11x503B21 (ball_cons yes11x503B22 (ball_cons yes11x503B23 (ball_cons yes11x503B24 (ball_cons yes11x503B25 (ball_cons yes11x503B26 (ball_cons yes11x503B27 (ball_cons yes11x503B28 (ball_cons yes11x503B29 (ball_cons yes11x503B30 (ball_cons yes11x503B31 (ball_cons yes11x503B32 (ball_cons yes11x503B33 (ball_cons yes11x503B34 (ball_cons yes11x503B35 (ball_cons yes11x503B36 (ball_cons yes11x503B37 (ball_cons yes11x503B38 (ball_cons yes11x503B39 (ball_cons yes11x503B40 (ball_cons yes11x503B41 (ball_cons yes11x503B42 (ball_cons yes11x503B43 (ball_cons yes11x503B44 (ball_cons yes11x503B45 (ball_cons yes11x503B46 (ball_nil))))))))))))))))))))))))))))))))))))))))))))))))
private theorem all11x503U : group11x503U.all pred11x503U = true :=
  checkedCases pred11x503U agree11x503U (ball_cons yes11x503U0 (ball_cons yes11x503U1 (ball_cons yes11x503U2 (ball_cons yes11x503U3 (ball_cons yes11x503U4 (ball_cons yes11x503U5 (ball_cons yes11x503U6 (ball_cons yes11x503U7 (ball_nil)))))))))
theorem verified11x503 : test11 root11x503 = true :=
  closeRecorded11 root11x503 group11x503B group11x503U pred11x503B pred11x503U (by decide +kernel) all11x503B all11x503U rfl rfl rfl rfl
end PEqualNP.Outside.V_meta_123881_aux
