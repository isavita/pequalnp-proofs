import RowSlice0069

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsf3f3f3f3c0c0c0c0h8

def floors : List (Nat × Nat) := [(0xf2f2f2f2c0c0c0c0,8)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f2f2f2f2c0c0c0c0_8,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf3f3f3f3c0c0c0c0 target 8 :=
  certifiedFloor 0xf3f3f3f3c0c0c0c0 target 0x5113531340008080 7 false (RootEleven.points 0xa2e0a0e080c04040)
    [[0xc0c0c0c0, 0xf3f30000c0c0, 0xf300f300c000c0, 0x303030300000000, 0x3333333300000000, 0x5151515140404040]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsf3f3f3f3c0c0c0c0h8

lemma f_f3f3f3f3c0c0c0c0_8 : LowU true 0xf3f3f3f3c0c0c0c0 target 8 := Rowsf3f3f3f3c0c0c0c0h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00aa00c000c000_6 : LowU true 0xaa00aa00c000c000 target 6 :=
  prove_lowU true true 0xaa00aa00c000c000 target 0xaa00a80080004000 [15, 30, 41] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55005500c000c000_6 : LowU true 0x55005500c000c000 target 6 :=
  prove_lowU true false 0x55005500c000c000 target 0x5100510040008000 [14, 31, 42, 58] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00c000c000_6 : LowU true 0xff00c000c000 target 6 :=
  prove_lowU true false 0xff00c000c000 target 0x530040008000 [14, 31, 42, 43, 45, 47] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00cf000000c000_6 : LowU true 0xf00cf000000c000 target 6 :=
  prove_lowU true true 0xf00cf000000c000 target 0xe008c0000004000 [15, 40, 41, 46, 56] [0xc0000000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0fcfcf0000c0c0_7 : LowU true 0xf0fcfcf0000c0c0 target 7 :=
  prove_lowU true true 0xf0fcfcf0000c0c0 target 0xe0c8ccc00004040 [7, 15, 32, 33, 40, 41, 46, 48, 49, 56] [0xf00cf000000c000] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f00cf000000c000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_303cfcf0000c0c0_7 : LowU true 0x303cfcf0000c0c0 target 7 :=
  prove_lowU true false 0x303cfcf0000c0c0 target 0x103430300008080 [6, 14, 34, 35, 38, 39, 42, 43, 47, 57] [0x300cf000000c000] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_300cf000000c000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0f30000c0c0_6 : LowU true 0xc0f30000c0c0 target 6 :=
  prove_lowU true false 0xc0f30000c0c0 target 0x401300008080 [6, 14, 37, 38, 39, 47] [0xc0000000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f3f30000c0c0_6 : LowU true 0xf3f30000c0c0 target 6 :=
  prove_lowU true false 0xf3f30000c0c0 target 0x531300008080 [6, 14, 37, 38, 39, 45, 47] [0xc0f30000c0c0] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0f30000c0c0_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888cccc8080c0c0_6 : LowU true 0x8888cccc8080c0c0 target 6 :=
  prove_lowU true true 0x8888cccc8080c0c0 target 0x88888ccc80804040 [7, 15, 46] [0x8080c0c08080c0c0] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_8080c0c08080c0c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444cccc4040c0c0_6 : LowU true 0x4444cccc4040c0c0 target 6 :=
  prove_lowU true true 0x4444cccc4040c0c0 target 0x4448ccc00404040 [7, 15, 30, 46, 62] [0x4040c0c04040c0c0] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4040c0c04040c0c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc0000c0c0_5 : LowU true 0xcccc0000c0c0 target 5 :=
  prove_lowU true true 0xcccc0000c0c0 target 0x8ccc00004040 [7, 15, 46] [0xc0c00000c0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_6666666600000000_6 : LowU true 0x6666666600000000 target 6 :=
  prove_lowU true true 0x6666666600000000 target 0x2664246400000000 [33, 41, 46, 49, 62] [0x6666000000000000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666000000000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7777777700000000_6 : LowU true 0x7777777700000000 target 6 :=
  prove_lowU true false 0x7777777700000000 target 0x5113531300000000 [34, 37, 38, 42, 45, 50, 53, 54, 57, 58, 61] [0x6666666600000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666666600000000_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
