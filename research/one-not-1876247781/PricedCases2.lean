import PricedFloor2

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def raw3567 : List ℕ := [29, 1856, 118784, 16781377, 67125508, 268502032]
theorem floor3567 : localRefute raw3567 486659933 10 1 := transfer_floor [(0, 25), (2, 7), (3, 31), (4, 13), (6, 26), (9, 32), (10, 14), (12, 28), (15, 34), (27, 30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) shapeBound2
theorem root3567 : RootImpossible 14 3567 := root_from_cut (by decide +kernel) floor3567
theorem root3999 : RootImpossible 14 3999 := root_from_cut (by decide +kernel) shapeBound2


end PEqualNP.Outside.V_meta_124687__k15
