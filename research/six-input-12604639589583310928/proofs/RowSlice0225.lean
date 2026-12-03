import RowSlice0224

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888cc0000880000_3 : LowU true 0x8888cc0000880000 target 3 :=
  prove_lowU true true 0x8888cc0000880000 target 0x88888c0000800000 [19, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_8888cccc008800cc_6_0 : List Nat := [0x23003041064840, 0x41280003041241, 0x1c4146101047043, 0x8401010810811c1, 0x1841c20a0002105, 0x4204204304a105, 0x1070c1041105184, 0xc19019002c4146, 0x41040001081081, 0x10c800088041287, 0x481c1041001082, 0x1840828000810c1, 0x1010810810c1105, 0x4146]
def trace_8888cccc008800cc_6 : List Nat := trace_8888cccc008800cc_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888cccc008800cc_6 : LowU true 0x8888cccc008800cc target 6 :=
  prove_lowU_T true true 0x8888cccc008800cc target 0x88888ccc00800040 [2, 3, 7, 19, 46] [0x4, 0x8, 0x80, 0x80000, 0x400000000000] [0x444400000044, 0x8888c0c0008800c0, 0x4444008800cc, 0x8080c0c0008000c0, 0x8880ccc0008000c0, 0x8080c0c0008800cc, 0x8800cc00008800cc, 0x8800cc008800cc, 0x8800cc, 0x8800cc4400000044, 0x8888444400880044, 0x8888cc0000880000] [3, 5, 5, 4, 5, 5, 5, 3, 2, 4, 4, 3] 5 trace_8888cccc008800cc_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400000044_3⟩, ⟨⟨by decide, by decide, by decide, f_8888c0c0008800c0_5⟩, ⟨⟨by decide, by decide, by decide, f_4444008800cc_5⟩, ⟨⟨by decide, by decide, by decide, f_8080c0c0008000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_8880ccc0008000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_8080c0c0008800cc_5⟩, ⟨⟨by decide, by decide, by decide, f_8800cc00008800cc_5⟩, ⟨⟨by decide, by decide, by decide, f_8800cc008800cc_3⟩, ⟨⟨by decide, by decide, by decide, f_8800cc_2⟩, ⟨⟨by decide, by decide, by decide, f_8800cc4400000044_4⟩, ⟨⟨by decide, by decide, by decide, f_8888444400880044_4⟩, ⟨⟨by decide, by decide, by decide, f_8888cc0000880000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00000000cc0000_4 : LowU true 0xcc00000000cc0000 target 4 :=
  prove_lowU true true 0xcc00000000cc0000 target 0x8c00000000c00000 [18, 19, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00880000cc0088_5 : LowU true 0xcc00880000cc0088 target 5 :=
  prove_lowU true true 0xcc00880000cc0088 target 0x8c00880000c00000 [3, 7, 18, 19, 62] [0xcc00000000cc0000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00000000cc0000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c800c80000c800c8_5 : LowU true 0xc800c80000c800c8 target 5 :=
  prove_lowU true true 0xc800c80000c800c8 target 0x8800880000c00040 [3, 7, 19, 46, 62] [0xc000c00000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c00000c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000cc0000c000cc_5 : LowU true 0xc000cc0000c000cc target 5 :=
  prove_lowU true true 0xc000cc0000c000cc target 0x80008c0000c00040 [2, 3, 7, 46, 62] [0xc000c00000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c00000c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000c00000cc00cc_5 : LowU true 0xc000c00000cc00cc target 5 :=
  prove_lowU true false 0xc000c00000cc00cc target 0x40004000000c008c [6, 22, 23, 47, 63] [0xc000c00000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c00000c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00000000cc00cc_5 : LowU true 0xcc00000000cc00cc target 5 :=
  prove_lowU true false 0xcc00000000cc00cc target 0x40000000000c008c [6, 22, 23, 58, 59, 63] [0xcc00000000cc0000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00000000cc0000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400440000440044_3 : LowU true 0x4400440000440044 target 3 :=
  prove_lowU true false 0x4400440000440044 target 0x4000400000040004 [6, 22, 42, 58] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00cc0000880088_4 : LowU true 0xcc00cc0000880088 target 4 :=
  prove_lowU true true 0xcc00cc0000880088 target 0x8c008c0000800000 [3, 7, 19, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400440000cc00cc_4 : LowU true 0x4400440000cc00cc target 4 :=
  prove_lowU true false 0x4400440000cc00cc target 0x40004000000c008c [6, 22, 23, 42, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cc00cc0000440044_4_0 : List Nat := [0x8008208008a2880, 0x8008a0800822, 0x800800800022880, 0x800822800000822, 0x8208008a28808a0, 0x800800800840000, 0x800800800800880, 0x8c0800800800840, 0x800880880880880, 0x800]
def trace_cc00cc0000440044_4 : List Nat := trace_cc00cc0000440044_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00cc0000440044_4 : LowU true 0xcc00cc0000440044 target 4 :=
  prove_lowU_T true true 0xcc00cc0000440044 target 0x8c008c0000400040 [2, 18, 46, 62] [0x4, 0x40000, 0x400000000000, 0x4000000000000000] [] [] 3 trace_cc00cc0000440044_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00cc0000cc00cc_6 : LowU true 0xcc00cc0000cc00cc target 6 :=
  prove_lowU true true 0xcc00cc0000cc00cc target 0x8c008c0000c00040 [2, 3, 7, 18, 19, 46, 62] [0xcc00000000cc0000, 0xc000c00000c000c0, 0xcc00880000cc0088, 0xcc00cc0000c000c0, 0xc800c80000c800c8, 0xc000cc0000c000cc, 0xc000c00000cc00cc, 0xcc00000000cc00cc, 0xc400c40000c400c4, 0xcc00000000cc, 0x4400440000440044, 0xcc00cc0000880088, 0x4400440000cc00cc, 0xcc00cc0000440044] [4, 4, 5, 5, 5, 5, 5, 5, 5, 4, 3, 4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00000000cc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_c000c00000c000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00880000cc0088_5⟩, ⟨⟨by decide, by decide, by decide, f_cc00cc0000c000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c800c80000c800c8_5⟩, ⟨⟨by decide, by decide, by decide, f_c000cc0000c000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_c000c00000cc00cc_5⟩, ⟨⟨by decide, by decide, by decide, f_cc00000000cc00cc_5⟩, ⟨⟨by decide, by decide, by decide, f_c400c40000c400c4_5⟩, ⟨⟨by decide, by decide, by decide, f_cc00000000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_4400440000440044_3⟩, ⟨⟨by decide, by decide, by decide, f_cc00cc0000880088_4⟩, ⟨⟨by decide, by decide, by decide, f_4400440000cc00cc_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00cc0000440044_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c000cc00cc_5 : LowU true 0xc0c000cc00cc target 5 :=
  prove_lowU true false 0xc0c000cc00cc target 0x4000000c008c [6, 22, 23, 38, 39, 47] [0xc0c000cc00c0] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c000cc00c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0c0c000cc00cc_5 : LowU true 0xc0c0c0c000cc00cc target 5 :=
  prove_lowU true true 0xc0c0c0c000cc00cc target 0x80c080c000c00040 [2, 3, 7, 18, 19, 46, 62] [0xc0c000cc00cc] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c000cc00cc_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ee000000cc_4 : LowU true 0xee000000cc target 4 :=
  prove_lowU true true 0xee000000cc target 0xec00000040 [2, 3, 7, 33] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
