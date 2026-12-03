import RowSlice0140

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffaaaa88888888h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0x4444000088888888,6), (0x5555000088880000,6), (0x4747020200000000,5), (0xaa00880088,4), (0x7700220000000000,4), (0x6666222200000000,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_4444000088888888_6,⟨f_5555000088880000_6,⟨f_4747020200000000_5,⟨f_aa00880088_4,⟨f_7700220000000000_4,⟨f_6666222200000000_6,True.intro⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffaaaa88888888 target 8 :=
  certifiedFloor 0xffffaaaa88888888 target 0xaeeca8a888800000 7 true (RootEleven.points 0x5113020200088888)
    [[0x88888888, 0xaaaa00008888, 0xff00aa00880088, 0xf0f0a0a08080808, 0x3333222200000000, 0x5555000000000000]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .split [.cut 3 [3076], .cut 4 [], .cut 0 [], .cut 0 []], .cut 0 [], .cut 5 [], .cut 4 [], .cut 5 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 5 [], .cut 4 [], .cut 5 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 3 [], .split [], .cut 4 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffaaaa88888888h8

lemma f_ffffaaaa88888888_8 : LowU true 0xffffaaaa88888888 target 8 := Rowsffffaaaa88888888h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44440000cc448800_5 : LowU true 0x44440000cc448800 target 5 :=
  prove_lowU true false 0x44440000cc448800 target 0x4000000044048800 [22, 27, 31, 50, 54, 58] [0x4444000044440000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000044440000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4448000c4448000_5 : LowU true 0xc4448000c4448000 target 5 :=
  prove_lowU true true 0xc4448000c4448000 target 0x8444800080400000 [15, 18, 26, 30, 62] [0x4444000044440000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000044440000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4408004c440800_5 : LowU true 0x4c4408004c440800 target 5 :=
  prove_lowU true true 0x4c4408004c440800 target 0xc44080008400000 [11, 18, 26, 30, 62] [0x4444000044440000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000044440000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc440000cc440000_4 : LowU true 0xcc440000cc440000 target 4 :=
  prove_lowU true true 0xcc440000cc440000 target 0x8c44000088400000 [18, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
