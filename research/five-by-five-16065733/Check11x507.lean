import Assemble11
import LiteralCases
import SplitRoot
import States11x507
import Leaf11x507B0
import Leaf11x507B6
import Leaf11x507B12
import Leaf11x507B18
import Leaf11x507B24
import Leaf11x507B30
import Leaf11x507B36
import Leaf11x507B42
import Leaf11x507U0
import Leaf11x507U6

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem all11x507B : group11x507B.all pred11x507B = true :=
  checkedCases pred11x507B agree11x507B (ball_cons yes11x507B0 (ball_cons yes11x507B1 (ball_cons yes11x507B2 (ball_cons yes11x507B3 (ball_cons yes11x507B4 (ball_cons yes11x507B5 (ball_cons yes11x507B6 (ball_cons yes11x507B7 (ball_cons yes11x507B8 (ball_cons yes11x507B9 (ball_cons yes11x507B10 (ball_cons yes11x507B11 (ball_cons yes11x507B12 (ball_cons yes11x507B13 (ball_cons yes11x507B14 (ball_cons yes11x507B15 (ball_cons yes11x507B16 (ball_cons yes11x507B17 (ball_cons yes11x507B18 (ball_cons yes11x507B19 (ball_cons yes11x507B20 (ball_cons yes11x507B21 (ball_cons yes11x507B22 (ball_cons yes11x507B23 (ball_cons yes11x507B24 (ball_cons yes11x507B25 (ball_cons yes11x507B26 (ball_cons yes11x507B27 (ball_cons yes11x507B28 (ball_cons yes11x507B29 (ball_cons yes11x507B30 (ball_cons yes11x507B31 (ball_cons yes11x507B32 (ball_cons yes11x507B33 (ball_cons yes11x507B34 (ball_cons yes11x507B35 (ball_cons yes11x507B36 (ball_cons yes11x507B37 (ball_cons yes11x507B38 (ball_cons yes11x507B39 (ball_cons yes11x507B40 (ball_cons yes11x507B41 (ball_cons yes11x507B42 (ball_cons yes11x507B43 (ball_cons yes11x507B44 (ball_cons yes11x507B45 (ball_cons yes11x507B46 (ball_nil))))))))))))))))))))))))))))))))))))))))))))))))
private theorem all11x507U : group11x507U.all pred11x507U = true :=
  checkedCases pred11x507U agree11x507U (ball_cons yes11x507U0 (ball_cons yes11x507U1 (ball_cons yes11x507U2 (ball_cons yes11x507U3 (ball_cons yes11x507U4 (ball_cons yes11x507U5 (ball_cons yes11x507U6 (ball_cons yes11x507U7 (ball_nil)))))))))
theorem verified11x507 : test11 root11x507 = true :=
  closeRecorded11 root11x507 group11x507B group11x507U pred11x507B pred11x507U (by decide +kernel) all11x507B all11x507U rfl rfl rfl rfl
end PEqualNP.Outside.V_meta_123881_aux
