import RowSlice0180

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffcccc44444444h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0x444400004444,4), (0xcc0044444400,6), (0x7700440044004400,6), (0x4444444444444444,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_444400004444_4,⟨f_cc0044444400_6,⟨f_7700440044004400_6,⟨f_4444444444444444_5,True.intro⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffcccc44444444 target 8 :=
  certifiedFloor 0xffffcccc44444444 target 0xaeec8ccc00404040 7 true (RootEleven.points 0x5113400044040404)
    [[0x44444444, 0xcccc00004444, 0xff00cc00440044, 0xf0f0c0c04040404, 0x3333000000000000, 0x5555444444444444]] floors [.split [.cut 0 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffcccc44444444h8

lemma f_ffffcccc44444444_8 : LowU true 0xffffcccc44444444 target 8 := Rowsffffcccc44444444h8.result

end SixInput128114
