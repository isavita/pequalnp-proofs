import RowSlice0023

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0cc00c000h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xc0f00000c000,5), (0xf0f0c000c000,6), (0xcc00c000cc00c000,5), (0xf0f0f0f0c000c000,6), (0x50505050c000c000,6), (0xc0f0c0f0c000c000,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_c0f00000c000_5,⟨f_f0f0c000c000_6,⟨f_cc00c000cc00c000_5,⟨f_f0f0f0f0c000c000_6,⟨f_50505050c000c000_6,⟨f_c0f0c0f0c000c000_6,True.intro⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfffff0f0cc00c000 target 8 :=
  certifiedFloor 0xfffff0f0cc00c000 target 0xaeeca0e088004000 7 true (RootEleven.points 0x5113501044008000)
    [[0xcc00c000, 0xf0f00000c000, 0xff00f000000000, 0xf0f00000c000000, 0x3333303000000000, 0x5555505044004000]] floors [.split [.cut 0 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 0 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 4 [], .cut 4 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 6 [], .cut 6 [], .cut 3 [], .cut 6 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 3 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 3 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsfffff0f0cc00c000h8

lemma f_fffff0f0cc00c000_8 : LowU true 0xfffff0f0cc00c000 target 8 := Rowsfffff0f0cc00c000h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000c0ccc0c0_6 : LowU true 0xc0000c0ccc0c0 target 6 :=
  prove_lowU true true 0xc0000c0ccc0c0 target 0xc000080c04040 [7, 15, 18, 19, 30] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc0c000ccc0c0_6 : LowU true 0xccc0c000ccc0c0 target 6 :=
  prove_lowU true true 0xccc0c000ccc0c0 target 0xcc80c000c04040 [7, 15, 18, 19, 46] [0xc0000000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0ccc000c0ccc000_6 : LowU true 0xc0ccc000c0ccc000 target 6 :=
  prove_lowU true true 0xc0ccc000c0ccc000 target 0x80cc800080c04000 [15, 18, 19, 30, 46, 62] [0xc0000000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0c0000cc0c0_5 : LowU true 0xcc0c0000cc0c0 target 5 :=
  prove_lowU true true 0xcc0c0000cc0c0 target 0xc80c000004040 [7, 15, 18, 19, 46] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00cc000c00cc000_5 : LowU true 0xc00cc000c00cc000 target 5 :=
  prove_lowU true false 0xc00cc000c00cc000 target 0x40004000400c8000 [14, 31, 47, 50, 51, 63] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
