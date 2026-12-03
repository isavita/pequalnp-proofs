import RowSlice0190

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsf0f0f00cccccc00h8

def floors : List (Nat × Nat) := [(0xcccccc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccccc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf0f0f00cccccc00 target 8 :=
  certifiedFloor 0xf0f0f00cccccc00 target 0x1030300440c8c00 7 false (RootEleven.points 0xe0c0c0088c04000)
    [[0xc0c0c000, 0xcccccc00, 0xf000000cc00, 0xf000000cc0000, 0x303030000000000, 0x505050044444400]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsf0f0f00cccccc00h8

lemma f_f0f0f00cccccc00_8 : LowU true 0xf0f0f00cccccc00 target 8 := Rowsf0f0f00cccccc00h8.result

namespace Rowsffff0000cccccc00h8

def floors : List (Nat × Nat) := [(0xcccccc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccccc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff0000cccccc00 target 8 :=
  certifiedFloor 0xffff0000cccccc00 target 0xaeec000088c04000 7 true (RootEleven.points 0x51130000440c8c00)
    [[0xcc00, 0xcccccc00, 0xff000000cc0000, 0xf0f00000c0c0c00, 0x3333000000000000, 0x5555000044444400]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff0000cccccc00h8

lemma f_ffff0000cccccc00_8 : LowU true 0xffff0000cccccc00 target 8 := Rowsffff0000cccccc00h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff0000cccccc00_8 : LowU true 0xff0000cccccc00 target 8 :=
  prove_lowU true false 0xff0000cccccc00 target 0x130000440c8c00 [14, 22, 23, 27, 31, 50, 51, 53, 54, 55] [0xcccccc00] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccccc00_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccccccccc000c000_6 : LowU true 0xccccccccc000c000 target 6 :=
  prove_lowU true true 0xccccccccc000c000 target 0x8ccc8ccc80004000 [15, 30, 46, 62] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccccc000c000_6 : LowU true 0xccccc000c000 target 6 :=
  prove_lowU true true 0xccccc000c000 target 0x8ccc80004000 [15, 30, 46] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44444444c0c0c0c0_6 : LowU true 0x44444444c0c0c0c0 target 6 :=
  prove_lowU true true 0x44444444c0c0c0c0 target 0x444044480c04040 [7, 15, 30, 46, 62] [0x44004400c000c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44004400c000c000_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
