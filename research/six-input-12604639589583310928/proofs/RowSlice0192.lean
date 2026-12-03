import RowSlice0191

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffccccc0c0c0c0h8

def floors : List (Nat × Nat) := [(0xffff0000c0c0c0c0,7), (0xc0c0c0c0,4), (0xc0c00000c0c0,4), (0xccccc000c000,6), (0xccccccccc000c000,6), (0xcc00cc00c000c000,5), (0xc0c0c0c0c0c0c0c0,5), (0x44444444c0c0c0c0,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000c0c0c0c0_7,⟨f_c0c0c0c0_4,⟨f_c0c00000c0c0_4,⟨f_ccccc000c000_6,⟨f_ccccccccc000c000_6,⟨f_cc00cc00c000c000_5,⟨f_c0c0c0c0c0c0c0c0_5,⟨f_44444444c0c0c0c0_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffccccc0c0c0c0 target 8 :=
  certifiedFloor 0xffffccccc0c0c0c0 target 0xaeec8ccc80c04040 7 true (RootEleven.points 0x5113400040008080)
    [[0xc0c0c0c0, 0xcccc0000c0c0, 0xff00cc00c000c0, 0xf0f0c0c00000000, 0x3333000000000000, 0x5555444440404040]] floors [.split [.cut 0 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 5 [], .cut 4 [], .cut 4 [], .cut 1 [], .cut 6 [], .cut 6 [], .cut 1 [], .cut 6 [], .cut 6 [], .cut 1 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 3 [], .cut 3 [], .cut 5 [], .cut 3 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 2 [], .cut 6 [], .cut 6 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffccccc0c0c0c0h8

lemma f_ffffccccc0c0c0c0_8 : LowU true 0xffffccccc0c0c0c0 target 8 := Rowsffffccccc0c0c0c0h8.result

end SixInput128114
