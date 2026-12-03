import RowSlice0154

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff0000c0c0h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xf3f30000c0c0,6), (0xff000000c000,5), (0xf0f00000c0c0,5), (0xcccc0000c0c0,5), (0x303cfcf0000c0c0,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_f3f30000c0c0_6,⟨f_ff000000c000_5,⟨f_f0f00000c0c0_5,⟨f_cccc0000c0c0_5,⟨f_303cfcf0000c0c0_7,True.intro⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffff0000c0c0 target 8 :=
  certifiedFloor 0xffffffff0000c0c0 target 0xaeecacec00004040 7 true (RootEleven.points 0x5113531300008080)
    [[0xc0c0, 0xffff0000c0c0, 0xff00ff000000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x5555555500004040]] floors [.split [.cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 4 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 5 [], .cut 5 [], .cut 1 [], .cut 5 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffffff0000c0c0h8

lemma f_ffffffff0000c0c0_8 : LowU true 0xffffffff0000c0c0 target 8 := Rowsffffffff0000c0c0h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2200ee0000004400_6 : LowU true 0x2200ee0000004400 target 6 :=
  prove_lowU true true 0x2200ee0000004400 target 0x2200ac0000004000 [10, 41, 46] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222eeee00004444_7 : LowU true 0x2222eeee00004444 target 7 :=
  prove_lowU true true 0x2222eeee00004444 target 0x2220acec00004040 [2, 10, 33, 41, 46, 49] [0x2200ee0000004400] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2200ee0000004400_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2200770000004400_6 : LowU true 0x2200770000004400 target 6 :=
  prove_lowU true false 0x2200770000004400 target 0x530000000400 [14, 42, 45, 57, 61] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222777700004444_7 : LowU true 0x2222777700004444 target 7 :=
  prove_lowU true false 0x2222777700004444 target 0x2531300000404 [6, 14, 34, 37, 38, 42, 45, 53, 57, 61] [0x2200770000004400] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2200770000004400_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_eeee00004444_6 : LowU true 0xeeee00004444 target 6 :=
  prove_lowU true true 0xeeee00004444 target 0xacec00004040 [2, 10, 33, 41, 46] [0xee0000004400] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ee0000004400_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
