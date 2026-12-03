import Assemble11
import LiteralCases
import SplitRoot
import States11x495
import Leaf11x495B0
import Leaf11x495B6
import Leaf11x495B12
import Leaf11x495B18
import Leaf11x495B24
import Leaf11x495B30
import Leaf11x495B36
import Leaf11x495B42
import Leaf11x495B48
import Leaf11x495U0
import Leaf11x495U6

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem all11x495B : group11x495B.all pred11x495B = true :=
  checkedCases pred11x495B agree11x495B (ball_cons yes11x495B0 (ball_cons yes11x495B1 (ball_cons yes11x495B2 (ball_cons yes11x495B3 (ball_cons yes11x495B4 (ball_cons yes11x495B5 (ball_cons yes11x495B6 (ball_cons yes11x495B7 (ball_cons yes11x495B8 (ball_cons yes11x495B9 (ball_cons yes11x495B10 (ball_cons yes11x495B11 (ball_cons yes11x495B12 (ball_cons yes11x495B13 (ball_cons yes11x495B14 (ball_cons yes11x495B15 (ball_cons yes11x495B16 (ball_cons yes11x495B17 (ball_cons yes11x495B18 (ball_cons yes11x495B19 (ball_cons yes11x495B20 (ball_cons yes11x495B21 (ball_cons yes11x495B22 (ball_cons yes11x495B23 (ball_cons yes11x495B24 (ball_cons yes11x495B25 (ball_cons yes11x495B26 (ball_cons yes11x495B27 (ball_cons yes11x495B28 (ball_cons yes11x495B29 (ball_cons yes11x495B30 (ball_cons yes11x495B31 (ball_cons yes11x495B32 (ball_cons yes11x495B33 (ball_cons yes11x495B34 (ball_cons yes11x495B35 (ball_cons yes11x495B36 (ball_cons yes11x495B37 (ball_cons yes11x495B38 (ball_cons yes11x495B39 (ball_cons yes11x495B40 (ball_cons yes11x495B41 (ball_cons yes11x495B42 (ball_cons yes11x495B43 (ball_cons yes11x495B44 (ball_cons yes11x495B45 (ball_cons yes11x495B46 (ball_cons yes11x495B47 (ball_cons yes11x495B48 (ball_cons yes11x495B49 (ball_cons yes11x495B50 (ball_cons yes11x495B51 (ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem all11x495U : group11x495U.all pred11x495U = true :=
  checkedCases pred11x495U agree11x495U (ball_cons yes11x495U0 (ball_cons yes11x495U1 (ball_cons yes11x495U2 (ball_cons yes11x495U3 (ball_cons yes11x495U4 (ball_cons yes11x495U5 (ball_cons yes11x495U6 (ball_cons yes11x495U7 (ball_nil)))))))))
theorem verified11x495 : test11 root11x495 = true :=
  closeRecorded11 root11x495 group11x495B group11x495U pred11x495B pred11x495U (by decide +kernel) all11x495B all11x495U rfl rfl rfl rfl
end PEqualNP.Outside.V_meta_123881_aux
