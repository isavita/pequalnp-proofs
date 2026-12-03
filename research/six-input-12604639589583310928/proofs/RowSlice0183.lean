import RowSlice0182

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff44004400h8

def floors : List (Nat × Nat) := [(0x555500004400,5), (0xffff000000000000,5), (0xee00ee0044004400,6), (0x4444444444004400,5), (0x4455445544004400,6), (0x4477447744004400,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_555500004400_5,⟨f_ffff000000000000_5,⟨f_ee00ee0044004400_6,⟨f_4444444444004400_5,⟨f_4455445544004400_6,⟨f_4477447744004400_7,True.intro⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffff44004400 target 8 :=
  certifiedFloor 0xffffffff44004400 target 0xaeecacec00004000 7 true (RootEleven.points 0x5113531344000400)
    [[0x44004400, 0xffff00004400, 0xff00ff00000000, 0xf0f0f0f04000400, 0x3333333300000000, 0x5555555544004400]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 1 [], .cut 4 [], .cut 4 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 5 [], .cut 5 [], .cut 2 [], .cut 5 [], .cut 2 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 2 [], .cut 5 [], .cut 5 [], .cut 5 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffffff44004400h8

lemma f_ffffffff44004400_8 : LowU true 0xffffffff44004400 target 8 := Rowsffffffff44004400h8.result

end SixInput128114
