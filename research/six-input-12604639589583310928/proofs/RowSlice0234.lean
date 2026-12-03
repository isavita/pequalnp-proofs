import RowSlice0233

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_cccc08080808_5_0 : List Nat := [0x840060001880, 0x1081800060001, 0x20000021020020, 0xe2023023022020, 0x18000400040c3, 0x8c0081800060020, 0x8008008c0880880, 0x11430c3000840, 0x8c0800800800060, 0x8c08808c0880880, 0x1030c38808c0]
def trace_cccc08080808_5 : List Nat := trace_cccc08080808_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc08080808_5 : LowU true 0xcccc08080808 target 5 :=
  prove_lowU_T true true 0xcccc08080808 target 0x8ccc08000000 [3, 11, 19, 46] [0x8, 0x800, 0x80000, 0x400000000000] [0xcccc00000000, 0xcccc00000808, 0xc4c400000000, 0xc8c808080808, 0x4c4c08080808] [2, 3, 2, 4, 4] 4 trace_cccc08080808_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc00000000_2⟩, ⟨⟨by decide, by decide, by decide, f_cccc00000808_3⟩, ⟨⟨by decide, by decide, by decide, f_c4c400000000_2⟩, ⟨⟨by decide, by decide, by decide, f_c8c808080808_4⟩, ⟨⟨by decide, by decide, by decide, f_4c4c08080808_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0c88088808_4 : LowU true 0xcc0c88088808 target 4 :=
  prove_lowU true true 0xcc0c88088808 target 0x8c0c88000000 [3, 11, 15, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc80888088_4 : LowU true 0xc0cc80888088 target 4 :=
  prove_lowU true true 0xc0cc80888088 target 0x80cc80800000 [3, 7, 15, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc088808880_4 : LowU true 0xccc088808880 target 4 :=
  prove_lowU true true 0xccc088808880 target 0x8cc088800000 [7, 11, 15, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc88880000_4 : LowU true 0xcccc88880000 target 4 :=
  prove_lowU true true 0xcccc88880000 target 0x8ccc88800000 [19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444488888888_4 : LowU true 0x444488888888 target 4 :=
  prove_lowU true false 0x444488888888 target 0x400000088888 [23, 27, 31, 34, 38, 42] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444488880000_4 : LowU true 0x444488880000 target 4 :=
  prove_lowU true true 0x444488880000 target 0x44488800000 [19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc88888888_6 : LowU true 0xcccc88888888 target 6 :=
  prove_lowU true true 0xcccc88888888 target 0x8ccc88800000 [3, 7, 11, 15, 19, 46] [0xcc0088888800, 0xc0c088888080, 0xcccc00880088, 0xcccc08080808, 0xcc0c88088808, 0xc0cc80888088, 0xccc088808880, 0x44cc00880088, 0x4c4c08080808, 0xcccc88880000, 0x444488888888, 0x444488880000] [5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc0088888800_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c088888080_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc00880088_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc08080808_5⟩, ⟨⟨by decide, by decide, by decide, f_cc0c88088808_4⟩, ⟨⟨by decide, by decide, by decide, f_c0cc80888088_4⟩, ⟨⟨by decide, by decide, by decide, f_ccc088808880_4⟩, ⟨⟨by decide, by decide, by decide, f_44cc00880088_4⟩, ⟨⟨by decide, by decide, by decide, f_4c4c08080808_4⟩, ⟨⟨by decide, by decide, by decide, f_cccc88880000_4⟩, ⟨⟨by decide, by decide, by decide, f_444488888888_4⟩, ⟨⟨by decide, by decide, by decide, f_444488880000_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaaff0000000000_5 : LowU true 0xaaaaff0000000000 target 5 :=
  prove_lowU true true 0xaaaaff0000000000 target 0xaaa8ac0000000000 [40, 41, 44, 46, 49] [0xff0000000000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff0000000000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaaa0a088888080_5 : LowU true 0xaaaaa0a088888080 target 5 :=
  prove_lowU true true 0xaaaaa0a088888080 target 0xaaa8a0a088800000 [7, 15, 19, 49] [0xaa00a000880080] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aa00a000880080_4⟩, True.intro⟩ (by decide +kernel)

def trace_aaaa555500000000_5_0 : List Nat := [0x8008648408a5880, 0x8658408a4800865, 0x8008a58008a4880, 0x860800925900864, 0x900920800865800, 0x964900965940924, 0x800922880925900, 0x920800962800960, 0x800960800921840, 0x920800961]
def trace_aaaa555500000000_5 : List Nat := trace_aaaa555500000000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaa555500000000_5 : LowU true 0xaaaa555500000000 target 5 :=
  prove_lowU_T true true 0xaaaa555500000000 target 0xaaa8044400000000 [32, 36, 40, 44, 46, 49] [0x100000000, 0x1000000000, 0x10000000000, 0x100000000000, 0x400000000000, 0x2000000000000] [] [] 4 trace_aaaa555500000000_5
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444488888888_5 : LowU true 0x444488888888 target 5 :=
  prove_lowU true false 0x444488888888 target 0x400000088888 [23, 27, 31, 34, 38, 42] [0x444488880000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444488880000_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
