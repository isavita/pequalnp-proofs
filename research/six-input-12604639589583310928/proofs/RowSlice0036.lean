import RowSlice0035

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_50f0000040c0_5_0 : List Nat := [0x800820800103840, 0x838c0120800803, 0xc38800808c0082, 0x41840840060003, 0x1020002040002, 0x20020021020, 0x8000420000a2, 0x10a0023000020, 0x81122001040021, 0x44120004021001, 0x44840041000041, 0x800082080002041, 0xa1020001041840, 0x41]
def trace_50f0000040c0_5 : List Nat := trace_50f0000040c0_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50f0000040c0_5 : LowU true 0x50f0000040c0 target 5 :=
  prove_lowU_T true true 0x50f0000040c0 target 0xe000004040 [7, 36, 44, 46] [0x80, 0x1000000000, 0x100000000000, 0x400000000000] [0x40c0000040c0, 0xf0000000c0, 0x50f000000000, 0x505000004040] [3, 3, 2, 2] 4 trace_50f0000040c0_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_40c0000040c0_3⟩, ⟨⟨by decide, by decide, by decide, f_f0000000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_50f000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_505000004040_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555505044444040_6 : LowU true 0x5555505044444040 target 6 :=
  prove_lowU true false 0x5555505044444040 target 0x5111501044040000 [6, 14, 22, 38, 50, 54, 58] [0x4444404044444040] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444404044444040_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44cc40c044cc40c0_6 : LowU true 0x44cc40c044cc40c0 target 6 :=
  prove_lowU true true 0x44cc40c044cc40c0 target 0x4cc00c000c04040 [7, 18, 19, 26, 30, 46, 62] [0x4444404044444040] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444404044444040_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00f000cc00c0_6 : LowU true 0xff00f000cc00c0 target 6 :=
  prove_lowU true true 0xff00f000cc00c0 target 0xec00e000c00040 [7, 18, 19, 36, 48, 49, 52] [0xaa00f0008800c0] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aa00f0008800c0_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000cc0000_4 : LowU true 0xff000000cc0000 target 4 :=
  prove_lowU true true 0xff000000cc0000 target 0xec000000c00000 [18, 19, 48, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555000044440000_4 : LowU true 0x5555000044440000 target 4 :=
  prove_lowU true false 0x5555000044440000 target 0x5111000044040000 [22, 50, 54, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55ff000000000000_4 : LowU true 0x55ff000000000000 target 4 :=
  prove_lowU true false 0x55ff000000000000 target 0x5113000000000000 [50, 51, 53, 54, 55, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50fa000040c80000_5 : LowU true 0x50fa000040c80000 target 5 :=
  prove_lowU true false 0x50fa000040c80000 target 0x5012000040080000 [22, 23, 51, 53, 54, 55] [0xfa000000c80000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fa000000c80000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55f0000044c00000_4 : LowU true 0x55f0000044c00000 target 4 :=
  prove_lowU true false 0x55f0000044c00000 target 0x5110000044000000 [22, 23, 53, 54, 55, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44cc000044cc0000_3 : LowU true 0x44cc000044cc0000 target 3 :=
  prove_lowU true true 0x44cc000044cc0000 target 0x4cc000000c00000 [18, 19, 26, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5500000044000000_2 : LowU true 0x5500000044000000 target 2 :=
  prove_lowU true false 0x5500000044000000 target 0x5100000044000000 [58] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5500000044cc0000_4 : LowU true 0x5500000044cc0000 target 4 :=
  prove_lowU true false 0x5500000044cc0000 target 0x51000000440c0000 [22, 23, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5533000044000000_4 : LowU true 0x5533000044000000 target 4 :=
  prove_lowU true false 0x5533000044000000 target 0x5113000044000000 [53, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55aa000044880000_4 : LowU true 0x55aa000044880000 target 4 :=
  prove_lowU true false 0x55aa000044880000 target 0x5102000044080000 [23, 51, 53, 55, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50f0000044cc0000_3 : LowU true 0x50f0000044cc0000 target 3 :=
  prove_lowU true false 0x50f0000044cc0000 target 0x50100000440c0000 [22, 23, 53, 54, 55] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_1133000044cc0000_3 : LowU true 0x1133000044cc0000 target 3 :=
  prove_lowU true false 0x1133000044cc0000 target 0x11130000440c0000 [22, 23, 53] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50f000044cc0000_3 : LowU true 0x50f000044cc0000 target 3 :=
  prove_lowU true false 0x50f000044cc0000 target 0x1030000440c0000 [22, 23, 50, 51, 58] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
