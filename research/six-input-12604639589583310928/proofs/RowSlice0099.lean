import RowSlice0098

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44c4000044c4_5 : LowU true 0x44c4000044c4 target 5 :=
  prove_lowU true true 0x44c4000044c4 target 0x4c400004040 [2, 7, 10, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c40000c4c4_5 : LowU true 0xc4c40000c4c4 target 5 :=
  prove_lowU true true 0xc4c40000c4c4 target 0x84c400004040 [2, 7, 10, 15, 46] [0x44c4000044c4] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44c4000044c4_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_550000004400_4 : LowU true 0x550000004400 target 4 :=
  prove_lowU true false 0x550000004400 target 0x510000000400 [14, 42] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f5000000c400_5 : LowU true 0xf5000000c400 target 5 :=
  prove_lowU true false 0xf5000000c400 target 0x510000008400 [14, 42, 45, 47] [0x550000004400] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_550000004400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f5f500000000_3 : LowU true 0xf5f500000000 target 3 :=
  prove_lowU true true 0xf5f500000000 target 0xa4e400000000 [32, 36, 40, 44, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_31310000c4c4_4_0 : List Nat := [0x20800800800, 0x8008208008a2880, 0x8000008a0800822, 0x8208008a2880820, 0x8808a0800822800, 0x800800800840000, 0x880800000800800, 0x800800800800800, 0x800800840800840, 0x880800]
def trace_31310000c4c4_4 : List Nat := trace_31310000c4c4_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_31310000c4c4_4 : LowU true 0x31310000c4c4 target 4 :=
  prove_lowU_T true false 0x31310000c4c4 target 0x111100008484 [6, 14, 37, 45] [0x40, 0x4000, 0x2000000000, 0x200000000000] [] [] 3 trace_31310000c4c4_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)

def trace_f5f50000c4c4_7_0 : List Nat := [0x60800044022004, 0x182020001046880, 0x818801418000c3, 0x1c11430e3002102, 0x1c30e7023022001, 0x8200030c31a3002, 0x142041162005043, 0x450c30c58c0084, 0xc18c0081081880, 0x41030a30020c2, 0x60800044104920, 0x200010419a2001, 0x8200030c31a3002, 0x1c4044044800043, 0x8000c3107122004, 0x70620011c10c4, 0x1c30c31e7003063, 0x30c30e38c0082, 0x411200010c3820, 0x84082122002044, 0x10c31200030c4, 0xc18c0081042062, 0x20c28c0083081]
def trace_f5f50000c4c4_7 : List Nat := trace_f5f50000c4c4_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f5f50000c4c4_7 : LowU true 0xf5f50000c4c4 target 7 :=
  prove_lowU_T true false 0xf5f50000c4c4 target 0x511100008484 [6, 14, 34, 37, 38, 39, 42, 45, 47] [0x40, 0x4000, 0x400000000, 0x2000000000, 0x4000000000, 0x8000000000, 0x40000000000, 0x200000000000, 0x800000000000] [0xf0f00000c0c0, 0xc4c40000c4c4, 0x555500004444, 0xf5000000c400, 0xf5000000c4, 0xf5f500000000, 0x31310000c4c4] [5, 5, 5, 5, 4, 3, 4] 6 trace_f5f50000c4c4_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0f00000c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c4c40000c4c4_5⟩, ⟨⟨by decide, by decide, by decide, f_555500004444_5⟩, ⟨⟨by decide, by decide, by decide, f_f5000000c400_5⟩, ⟨⟨by decide, by decide, by decide, f_f5000000c4_4⟩, ⟨⟨by decide, by decide, by decide, f_f5f500000000_3⟩, ⟨⟨by decide, by decide, by decide, f_31310000c4c4_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_eeee0000cccc_7 : LowU true 0xeeee0000cccc target 7 :=
  prove_lowU true true 0xeeee0000cccc target 0xacec00004040 [2, 3, 7, 10, 11, 15, 33, 41, 46] [0xee000000cc00] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ee000000cc00_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000cc00_6 : LowU true 0xff000000cc00 target 6 :=
  prove_lowU true false 0xff000000cc00 target 0x530000008c00 [14, 42, 43, 45, 47] [0xee000000cc00] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ee000000cc00_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888c0008888c000_6 : LowU true 0x8888c0008888c000 target 6 :=
  prove_lowU true true 0x8888c0008888c000 target 0x8888800088804000 [15, 19, 46] [0xc0000000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_808cc000808cc00_6 : LowU true 0x808cc000808cc00 target 6 :=
  prove_lowU true true 0x808cc000808cc00 target 0x8088c0008004000 [10, 11, 15, 19, 46] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800cc008800cc00_5 : LowU true 0x8800cc008800cc00 target 5 :=
  prove_lowU true true 0x8800cc008800cc00 target 0x88008c0088004000 [10, 11, 15, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000000cc00_4 : LowU true 0xc0000000cc00 target 4 :=
  prove_lowU true false 0xc0000000cc00 target 0x400000008c00 [14, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8080c0008888cc00_6 : LowU true 0x8080c0008888cc00 target 6 :=
  prove_lowU true true 0x8080c0008888cc00 target 0x8080800088804000 [10, 11, 15, 19, 46] [0xc0000000cc00] [4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000cc00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8088c0008088c000_5 : LowU true 0x8088c0008088c000 target 5 :=
  prove_lowU true true 0x8088c0008088c000 target 0x8088800080804000 [15, 19, 46] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_88cc000088cc00_5 : LowU true 0x88cc000088cc00 target 5 :=
  prove_lowU true true 0x88cc000088cc00 target 0x888c0000804000 [10, 11, 15, 19, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800008888cc00_5 : LowU true 0x8800008888cc00 target 5 :=
  prove_lowU true true 0x8800008888cc00 target 0x88000088804000 [10, 11, 15, 19] [0x8888cc00] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_8888cc00_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
