import RootConfig11
import SplitRoot

namespace PEqualNP.Outside.V_meta_123881_aux

set_option maxRecDepth 10000 in
theorem closeRecorded11 (q : St) (bs us : List St) (pb pu : St → Bool)
    (notGoal : !isGoalW 16065733 q.ws = true)
    (hb : bs.all pb = true) (hu : us.all pu = true)
    (eb : bs = kidsLB 33554431 rootPairs rootGuard 10 q)
    (eu : us = kidsLU 33554431 rootPairs rootGuard 10 q)
    (fb : pb = fun s => !noptF 33554431 16065733 17488698 rootPairs rootGuard 10 11 s.ls s.pz s.ws)
    (fu : pu = fun s => !noptF 33554431 16065733 17488698 rootPairs rootGuard 10 10 s.ls s.pz s.ws) :
    test11 q = true := by
  subst bs us pb pu
  exact splitPositiveRoot 33554431 16065733 17488698 rootPairs rootGuard 8 10 q notGoal hb hu

end PEqualNP.Outside.V_meta_123881_aux
