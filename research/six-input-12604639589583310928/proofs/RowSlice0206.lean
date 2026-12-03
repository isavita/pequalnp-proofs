import RowSlice0205

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsa0afafa0808c8c8h8

def floors : List (Nat × Nat) := [(0xa0afafa00000000,6), (0xc0f00000c0c0,5), (0xf0f00000c000,5), (0xfa000000c800,5), (0xc0c00000c0c0,4), (0x5a5a00004848,5), (0x808404008084040,5), (0xf0500000c040,5), (0x50f0000040c0,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_a0afafa00000000_6,⟨f_c0f00000c0c0_5,⟨f_f0f00000c000_5,⟨f_fa000000c800_5,⟨f_c0c00000c0c0_4,⟨f_5a5a00004848_5,⟨f_808404008084040_5,⟨f_f0500000c040_5,⟨f_50f0000040c0_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xa0afafa0808c8c8 target 8 :=
  certifiedFloor 0xa0afafa0808c8c8 target 0xa08a8e808004040 7 true (RootEleven.points 0x2521200088888)
    [[0x808c8c8, 0x505000004040, 0xf0f00000c0c0, 0xfafa0000c8c8, 0xa00fa000800c8, 0x202323200000000]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 1 [], .cut 1 [], .cut 6 [], .cut 6 [], .cut 1 [], .cut 1 [], .cut 7 [], .cut 7 [], .cut 8 [], .cut 7 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 1 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsa0afafa0808c8c8h8

lemma f_a0afafa0808c8c8_8 : LowU true 0xa0afafa0808c8c8 target 8 := Rowsa0afafa0808c8c8h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8844cc008844cc_6 : LowU true 0x8844cc008844cc target 6 :=
  prove_lowU true true 0x8844cc008844cc target 0x8804cc00804040 [2, 3, 7, 10, 19, 46] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44ff00004400_6 : LowU true 0x44ff00004400 target 6 :=
  prove_lowU true true 0x44ff00004400 target 0x4ec00004000 [10, 32, 33, 36, 46] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44c044c044c044c0_6 : LowU true 0x44c044c044c044c0 target 6 :=
  prove_lowU true true 0x44c044c044c044c0 target 0x4c004c000c04040 [7, 10, 26, 30, 46, 62] [0x44c0000044c0] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44c0000044c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33003300cc00cc_5 : LowU true 0x33003300cc00cc target 5 :=
  prove_lowU true false 0x33003300cc00cc target 0x130013000c008c [6, 22, 23, 37, 53] [0x33000000cc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_33000000cc_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
