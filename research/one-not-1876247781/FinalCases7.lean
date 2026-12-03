import FinalFloor7

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def raw3039 : List ℕ := [3520, 225280, 922746880, 1090523200, 2181046400, 4362092800, 34896742400]
theorem floor3039 : localRefute raw3039 59978776000 11 1 := transfer_floor [(9, 11), (15, 17), (27, 29), (33, 35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) shapeBound7
theorem root3039 : RootImpossible 14 3039 := root_from_cut (by decide +kernel) floor3039
def raw3579 : List ℕ := [29, 1856, 486539264, 31138512896, 1090523201, 4362092804, 17448371216]
theorem floor3579 : localRefute raw3579 31625172829 11 1 := transfer_floor [(0, 25), (2, 7), (3, 31), (4, 13), (6, 26), (9, 32), (10, 14), (12, 28), (15, 34), (27, 30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) shapeBound7
theorem root3579 : RootImpossible 14 3579 := root_from_cut (by decide +kernel) floor3579


end PEqualNP.Outside.V_meta_124687__k15
