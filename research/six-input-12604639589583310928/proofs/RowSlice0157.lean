import RowSlice0156

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff00004444h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xeeee00004444,6), (0xff0000004400,5), (0xcccc00004444,5), (0x555500004444,5), (0x2222eeee00004444,7), (0x2222777700004444,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_eeee00004444_6,⟨f_ff0000004400_5,⟨f_cccc00004444_5,⟨f_555500004444_5,⟨f_2222eeee00004444_7,⟨f_2222777700004444_7,True.intro⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffff00004444 target 8 :=
  certifiedFloor 0xffffffff00004444 target 0xaeecacec00004040 7 true (RootEleven.points 0x5113531300000404)
    [[0x4444, 0xffff00004444, 0xff00ff00000044, 0xf0f0f0f00000404, 0x3333333300000000, 0x5555555500004444]] floors [.split [.cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 4 [], .cut 1 [], .cut 5 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 6 [], .cut 5 [], .cut 5 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffffff00004444h8

lemma f_ffffffff00004444_8 : LowU true 0xffffffff00004444 target 8 := Rowsffffffff00004444h8.result

end SixInput128114
