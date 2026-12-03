import Assemble11
import LiteralCases
import SplitRoot
import States11x510
import Leaf11x510B0
import Leaf11x510B6
import Leaf11x510B12
import Leaf11x510B18
import Leaf11x510B24
import Leaf11x510B30
import Leaf11x510B36
import Leaf11x510B42
import Leaf11x510U0
import Leaf11x510U6

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem all11x510B : group11x510B.all pred11x510B = true :=
  checkedCases pred11x510B agree11x510B (ball_cons yes11x510B0 (ball_cons yes11x510B1 (ball_cons yes11x510B2 (ball_cons yes11x510B3 (ball_cons yes11x510B4 (ball_cons yes11x510B5 (ball_cons yes11x510B6 (ball_cons yes11x510B7 (ball_cons yes11x510B8 (ball_cons yes11x510B9 (ball_cons yes11x510B10 (ball_cons yes11x510B11 (ball_cons yes11x510B12 (ball_cons yes11x510B13 (ball_cons yes11x510B14 (ball_cons yes11x510B15 (ball_cons yes11x510B16 (ball_cons yes11x510B17 (ball_cons yes11x510B18 (ball_cons yes11x510B19 (ball_cons yes11x510B20 (ball_cons yes11x510B21 (ball_cons yes11x510B22 (ball_cons yes11x510B23 (ball_cons yes11x510B24 (ball_cons yes11x510B25 (ball_cons yes11x510B26 (ball_cons yes11x510B27 (ball_cons yes11x510B28 (ball_cons yes11x510B29 (ball_cons yes11x510B30 (ball_cons yes11x510B31 (ball_cons yes11x510B32 (ball_cons yes11x510B33 (ball_cons yes11x510B34 (ball_cons yes11x510B35 (ball_cons yes11x510B36 (ball_cons yes11x510B37 (ball_cons yes11x510B38 (ball_cons yes11x510B39 (ball_cons yes11x510B40 (ball_cons yes11x510B41 (ball_cons yes11x510B42 (ball_cons yes11x510B43 (ball_cons yes11x510B44 (ball_cons yes11x510B45 (ball_cons yes11x510B46 (ball_nil))))))))))))))))))))))))))))))))))))))))))))))))
private theorem all11x510U : group11x510U.all pred11x510U = true :=
  checkedCases pred11x510U agree11x510U (ball_cons yes11x510U0 (ball_cons yes11x510U1 (ball_cons yes11x510U2 (ball_cons yes11x510U3 (ball_cons yes11x510U4 (ball_cons yes11x510U5 (ball_cons yes11x510U6 (ball_cons yes11x510U7 (ball_nil)))))))))
theorem verified11x510 : test11 root11x510 = true :=
  closeRecorded11 root11x510 group11x510B group11x510U pred11x510B pred11x510U (by decide +kernel) all11x510B all11x510U rfl rfl rfl rfl
end PEqualNP.Outside.V_meta_123881_aux
