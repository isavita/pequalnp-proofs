import PricedFloor3

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def raw3055 : List ℕ := [233472, 14942208, 61203283968, 1090785280, 8726282240, 34905128960]
theorem floor3055 : localRefute raw3055 62174760960 10 1 := transfer_floor [(0, 29), (2, 23), (3, 35), (4, 17), (12, 28), (14, 22), (15, 34), (18, 26), (21, 32), (27, 30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) shapeBound3
theorem root3055 : RootImpossible 14 3055 := root_from_cut (by decide +kernel) floor3055
theorem root4027 : RootImpossible 14 4027 := root_from_cut (by decide +kernel) shapeBound3


end PEqualNP.Outside.V_meta_124687__k15
