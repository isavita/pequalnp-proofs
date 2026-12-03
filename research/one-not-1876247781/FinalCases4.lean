import FinalFloor4

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def raw3582 : List ℕ := [1856, 118784, 486539264, 16781377, 67125508, 268502032]
theorem floor3582 : localRefute raw3582 486659933 10 1 := transfer_floor [(0, 25), (2, 7), (3, 31), (4, 13), (6, 26), (9, 32), (10, 14), (12, 28), (15, 34), (27, 30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) shapeBound4
theorem root3582 : RootImpossible 14 3582 := root_from_cut (by decide +kernel) floor3582
theorem root3935 : RootImpossible 14 3935 := root_from_cut (by decide +kernel) shapeBound4


end PEqualNP.Outside.V_meta_124687__k15
