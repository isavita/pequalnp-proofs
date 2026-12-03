import PricedFloor1

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem root3067 : RootImpossible 14 3067 := root_from_cut (by decide +kernel) shapeBound1
def raw3965 : List ℕ := [204800, 13107200, 838860800, 272696320, 545392640]
theorem floor3965 : localRefute raw3965 852176000 9 1 := transfer_floor [(1, 17), (2, 29), (2, 7), (2, 16), (4, 11), (4, 13), (8, 19), (8, 28), (10, 14), (10, 23), (10, 25), (22, 26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) shapeBound1
theorem root3965 : RootImpossible 14 3965 := root_from_cut (by decide +kernel) floor3965


end PEqualNP.Outside.V_meta_124687__k15
