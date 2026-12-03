import FinalFloor5

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem root2043 : RootImpossible 14 2043 := root_from_cut (by decide +kernel) shapeBound5
def raw3966 : List ℕ := [1472, 94208, 385875968, 16781377, 67125508, 268502032]
theorem floor3966 : localRefute raw3966 385971671 10 1 := transfer_floor [(0, 23), (1, 17), (2, 29), (4, 11), (6, 22), (7, 16), (8, 28), (12, 19), (14, 25), (20, 24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) shapeBound5
theorem root3966 : RootImpossible 14 3966 := root_from_cut (by decide +kernel) floor3966


end PEqualNP.Outside.V_meta_124687__k15
