import RowSlice0073

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000c000c000_4 : LowU true 0xc000c000c000 target 4 :=
  prove_lowU true false 0xc000c000c000 target 0x400040008000 [14, 31, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4000000c400_4 : LowU true 0xc4000000c400 target 4 :=
  prove_lowU true false 0xc4000000c400 target 0x400000008400 [14, 42, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c400c400c400_6 : LowU true 0xc400c400c400 target 6 :=
  prove_lowU true false 0xc400c400c400 target 0x400044008400 [14, 31, 42, 47] [0xc000c000c000, 0x440044004400, 0xc4000000c400, 0xc400c400] [4, 4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000c000_4⟩, ⟨⟨by decide, by decide, by decide, f_440044004400_4⟩, ⟨⟨by decide, by decide, by decide, f_c4000000c400_4⟩, ⟨⟨by decide, by decide, by decide, f_c400c400_4⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_440044444400_5 : LowU true 0x440044444400 target 5 :=
  prove_lowU true false 0x440044444400 target 0x400044040400 [14, 22, 42] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c004c4c4c00_6 : LowU true 0x4c004c4c4c00 target 6 :=
  prove_lowU true false 0x4c004c4c4c00 target 0x4000440c0c00 [14, 22, 27, 42, 43] [0x440044444400] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440044444400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444444444444_5 : LowU true 0x444444444444 target 5 :=
  prove_lowU true false 0x444444444444 target 0x400044040404 [6, 14, 22, 34, 38, 42] [0x440044444400] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440044444400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c084c084c08_6 : LowU true 0x4c084c084c08 target 6 :=
  prove_lowU true false 0x4c084c084c08 target 0x400044080c08 [14, 27, 35, 42, 43] [0x440044004400] [4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440044004400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444444004400_5 : LowU true 0x444444004400 target 5 :=
  prove_lowU true false 0x444444004400 target 0x400044000400 [14, 34, 38, 42] [0x440044004400] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440044004400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c4c004c00_6 : LowU true 0x4c4c4c004c00 target 6 :=
  prove_lowU true true 0x4c4c4c004c00 target 0xc4c08004000 [10, 11, 26, 30, 46] [0x444444004400] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444444004400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444044404440_5 : LowU true 0x444044404440 target 5 :=
  prove_lowU true true 0x444044404440 target 0x44000404040 [10, 26, 30, 46] [0x440044004400] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440044004400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c404c404c40_6 : LowU true 0x4c404c404c40 target 6 :=
  prove_lowU true true 0x4c404c404c40 target 0xc4008404040 [10, 11, 26, 30, 46] [0x444044404440] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444044404440_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8084c4c0808_5 : LowU true 0x8084c4c0808 target 5 :=
  prove_lowU true false 0x8084c4c0808 target 0x440c0808 [22, 27, 35, 43] [0x4c4c0000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c4c0000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40404c4c4040_5 : LowU true 0x40404c4c4040 target 5 :=
  prove_lowU true false 0x40404c4c4040 target 0x4000440c0000 [6, 14, 22, 27, 38] [0x4c4c0000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c4c0000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_484848484848_5 : LowU true 0x484848484848 target 5 :=
  prove_lowU true true 0x484848484848 target 0x84808404040 [3, 11, 19, 30, 46] [0x484800004848] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_484800004848_4⟩, True.intro⟩ (by decide +kernel)

def trace_4c4c00004c4c_4_0 : List Nat := [0x8008008008a4880, 0x924900880800824, 0x800824800820800, 0x20800922880920, 0x880920800022800, 0x800800800800800, 0x800800900800840, 0x900000000900800, 0x840800800800880]
def trace_4c4c00004c4c_4 : List Nat := trace_4c4c00004c4c_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c00004c4c_4 : LowU true 0x4c4c00004c4c target 4 :=
  prove_lowU_T true true 0x4c4c00004c4c target 0xc4c00004040 [2, 3, 10, 11, 46] [0x4, 0x8, 0x400, 0x800, 0x400000000000] [] [] 3 trace_4c4c00004c4c_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444444440000_3 : LowU true 0x444444440000 target 3 :=
  prove_lowU true false 0x444444440000 target 0x400044040000 [22, 34, 38, 42] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0c0c0000_2 : LowU true 0xc0c0c0c0000 target 2 :=
  prove_lowU true true 0xc0c0c0c0000 target 0xc0c08000000 [18, 19, 26] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_4c4c4c4c0000_5_0 : List Nat := [0x60060001881880, 0x63001081840042, 0x60020020022000, 0x840800081061001, 0x630230030e3002, 0x8000810c1800, 0x800900081800062, 0x880800900800800, 0x8800828a1002800, 0xe48400e08008e4, 0x8400028408e0800, 0x800000840060001, 0x2800]
def trace_4c4c4c4c0000_5 : List Nat := trace_4c4c4c4c0000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c4c4c0000_5 : LowU true 0x4c4c4c4c0000 target 5 :=
  prove_lowU_T true true 0x4c4c4c4c0000 target 0xc4c08400000 [18, 19, 26, 30, 46] [0x40000, 0x80000, 0x4000000, 0x40000000, 0x400000000000] [0x4c4c0000, 0x444444440000, 0xc0c0c0c0000] [3, 3, 2] 4 trace_4c4c4c4c0000_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c4c0000_3⟩, ⟨⟨by decide, by decide, by decide, f_444444440000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c0000_2⟩, True.intro⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0c0c0c0c_3 : LowU true 0xc0c0c0c0c0c target 3 :=
  prove_lowU true false 0xc0c0c0c0c0c target 0x40c0c0c [27, 34, 35, 42, 43] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c08080808_4 : LowU true 0x4c4c08080808 target 4 :=
  prove_lowU true true 0x4c4c08080808 target 0xc4c08000000 [3, 11, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
