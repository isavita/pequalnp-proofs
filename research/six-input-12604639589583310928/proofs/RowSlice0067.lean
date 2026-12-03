import RowSlice0066

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfafafafac8c8c8c8h9

def floors : List (Nat × Nat) := [(0xfafafa0000000000,6), (0xc0c8c0c8,5), (0xf0f00000c0c0,5), (0xf0f0f0f0c000c000,6), (0xf000f0c0c0c0c0,6), (0xfa00fa00c800c8,6), (0xc0c0c0c0c0c0c0c0,5), (0xc0c0c0c0,4), (0x30303030c0c0c0c0,6), (0xc8c8c0c0c8c8c0c0,7), (0xc8c8c800c8c8c800,7), (0xf0f0f000c0c0c0,6), (0xfa0000c8c80000,6), (0xfa000000c800,5), (0x50f050f040c040c0,6), (0xf050f050c040c040,6), (0x4848484848484848,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_fafafa0000000000_6,⟨f_c0c8c0c8_5,⟨f_f0f00000c0c0_5,⟨f_f0f0f0f0c000c000_6,⟨f_f000f0c0c0c0c0_6,⟨f_fa00fa00c800c8_6,⟨f_c0c0c0c0c0c0c0c0_5,⟨f_c0c0c0c0_4,⟨f_30303030c0c0c0c0_6,⟨f_c8c8c0c0c8c8c0c0_7,⟨f_c8c8c800c8c8c800_7,⟨f_f0f0f000c0c0c0_6,⟨f_fa0000c8c80000_6,⟨f_fa000000c800_5,⟨f_50f050f040c040c0_6,⟨f_f050f050c040c040_6,⟨f_4848484848484848_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfafafafac8c8c8c8 target 9 :=
  certifiedFloor 0xfafafafac8c8c8c8 target 0xaae8a8e888c04040 8 true (RootEleven.points 0x5012521240088888)
    [[0xc8c8c8c8, 0xfafa0000c8c8, 0xfa00fa00c800c8, 0xa0a0a0a08080808, 0x3232323200000000, 0x5050505040404040]] floors [.split [.cut 0 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 3 [], .cut 4 [], .cut 5 [], .cut 1 [], .cut 6 [], .cut 1 [], .cut 7 [], .cut 6 [], .cut 8 [], .cut 9 [], .cut 9 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 1 [], .cut 10 [], .cut 11 [], .cut 10 [], .cut 10 [], .cut 9 [], .cut 2 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 12 [], .cut 2 [], .cut 12 [], .cut 2 [], .cut 6 [], .cut 5 [], .cut 13 [], .cut 6 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 13 [], .cut 14 [], .cut 15 [], .cut 5 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 16 [], .cut 16 [], .cut 16 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 9 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsfafafafac8c8c8c8h9

lemma f_fafafafac8c8c8c8_9 : LowU true 0xfafafafac8c8c8c8 target 9 := Rowsfafafafac8c8c8c8h9.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0c0c0c0c0_6 : LowU true 0xf0c0c0c0c0 target 6 :=
  prove_lowU true true 0xf0c0c0c0c0 target 0xe080c04040 [7, 15, 30, 36] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0c0c0c0c0_6 : LowU true 0xf0f0c0c0c0c0 target 6 :=
  prove_lowU true true 0xf0f0c0c0c0c0 target 0xa0e080c04040 [7, 15, 30, 36, 44, 46] [0xf0c0c0c0c0] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0c0c0c0c0_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_800080c0c0c0c0_5 : LowU true 0x800080c0c0c0c0 target 5 :=
  prove_lowU true true 0x800080c0c0c0c0 target 0x80008080c04040 [7, 15, 30] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80808080c0c0c0c0_5 : LowU true 0x80808080c0c0c0c0 target 5 :=
  prove_lowU true true 0x80808080c0c0c0c0 target 0x8080808080c04040 [7, 15, 30] [0x800080c0c0c0c0] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_800080c0c0c0c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40404040c000c000_5 : LowU true 0x40404040c000c000 target 5 :=
  prove_lowU true false 0x40404040c000c000 target 0x4000400040008000 [14, 31, 38, 54] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40404040c0c0c0c0_5 : LowU true 0x40404040c0c0c0c0 target 5 :=
  prove_lowU true true 0x40404040c0c0c0c0 target 0x40004080c04040 [7, 15, 30, 46, 62] [0x40404040c000c000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_40404040c000c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e200e200c000c000_5 : LowU true 0xe200e200c000c000 target 5 :=
  prove_lowU true true 0xe200e200c000c000 target 0xa200a00080004000 [15, 30, 41, 46, 62] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a200a200c000c000_5 : LowU true 0xa200a200c000c000 target 5 :=
  prove_lowU true true 0xa200a200c000c000 target 0xa200a00080004000 [15, 30, 41] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a2a2a2a2c0c0c0c0_6 : LowU true 0xa2a2a2a2c0c0c0c0 target 6 :=
  prove_lowU true true 0xa2a2a2a2c0c0c0c0 target 0xa2a0a0a080c04040 [7, 15, 30, 33, 41, 49] [0xa200a200c000c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a200a200c000c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e2e20000c0c0_5 : LowU true 0xe2e20000c0c0 target 5 :=
  prove_lowU true true 0xe2e20000c0c0 target 0xa0e000004040 [7, 15, 33, 41, 46] [0xc0c00000c0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
