import RowSlice0030

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0c0c0c0c0h8

def floors : List (Nat × Nat) := [(0xffff0000c0c0c0c0,7), (0xc0c0c0c0,4), (0xc0f00000c0c0,5), (0xf0f0c000c000,6), (0xcf00c000c000c000,6), (0xc0c0c0c0c0c0c0c0,5), (0x50505050c0c0c0c0,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000c0c0c0c0_7,⟨f_c0c0c0c0_4,⟨f_c0f00000c0c0_5,⟨f_f0f0c000c000_6,⟨f_cf00c000c000c000_6,⟨f_c0c0c0c0c0c0c0c0_5,⟨f_50505050c0c0c0c0_6,True.intro⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfffff0f0c0c0c0c0 target 8 :=
  certifiedFloor 0xfffff0f0c0c0c0c0 target 0xaeeca0e080c04040 7 true (RootEleven.points 0x5113501040008080)
    [[0xc0c0c0c0, 0xf0f00000c0c0, 0xff00f000c000c0, 0xf0f000000000000, 0x3333303000000000, 0x5555505040404040]] floors [.split [.cut 0 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 1 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 2 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsfffff0f0c0c0c0c0h8

lemma f_fffff0f0c0c0c0c0_8 : LowU true 0xfffff0f0c0c0c0c0 target 8 := Rowsfffff0f0c0c0c0c0h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5f5f00004c4c0000_6 : LowU true 0x5f5f00004c4c0000 target 6 :=
  prove_lowU true false 0x5f5f00004c4c0000 target 0x51130000440c0000 [22, 27, 50, 51, 54, 57, 58, 59] [0x4c4c00004c4c0000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c4c00004c4c0000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0000000c0_3 : LowU true 0xf0000000c0 target 3 :=
  prove_lowU true true 0xf0000000c0 target 0xe000000040 [7, 36] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00a000880080_4 : LowU true 0xaa00a000880080 target 4 :=
  prove_lowU true true 0xaa00a000880080 target 0xa800a000800000 [7, 19, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800c0008800c0_3 : LowU true 0x8800c0008800c0 target 3 :=
  prove_lowU true true 0x8800c0008800c0 target 0x8800c000800040 [7, 19] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa000000880000_2 : LowU true 0xaa000000880000 target 2 :=
  prove_lowU true true 0xaa000000880000 target 0xa8000000800000 [19, 49] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
