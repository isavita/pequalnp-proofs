import FinalFloor6

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def raw3070 : List ℕ := [3840, 245760, 1006632960, 67125508, 134251016, 537004064]
theorem floor3070 : localRefute raw3070 1006882620 10 1 := transfer_floor [(0, 2), (6, 14), (8, 12), (9, 15), (10, 16), (11, 17), (24, 26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) shapeBound6
theorem root3070 : RootImpossible 14 3070 := root_from_cut (by decide +kernel) floor3070


end PEqualNP.Outside.V_meta_124687__k15
