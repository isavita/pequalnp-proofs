import RowSlice0108

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0000000c000c0_3 : LowU true 0xf0000000c000c0 target 3 :=
  prove_lowU true true 0xf0000000c000c0 target 0xe0000000c00040 [7, 52] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4000000c400c4_3 : LowU true 0xc4000000c400c4 target 3 :=
  prove_lowU true true 0xc4000000c400c4 target 0xc4000000c00040 [2, 7, 18] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c400c4_2 : LowU true 0xc400c4 target 2 :=
  prove_lowU true false 0xc400c4 target 0x40084 [6, 22, 23] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f5000000c400c4_5 : LowU true 0xf5000000c400c4 target 5 :=
  prove_lowU true true 0xf5000000c400c4 target 0xe4000000c00040 [2, 7, 18, 48, 52] [0xf5000000c40000, 0xf0000000c000c0, 0xc4000000c400c4, 0xc400c4] [3, 3, 3, 2] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f5000000c40000_3⟩, ⟨⟨by decide, by decide, by decide, f_f0000000c000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_c4000000c400c4_3⟩, ⟨⟨by decide, by decide, by decide, f_c400c4_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_330000000000cc_4 : LowU true 0x330000000000cc target 4 :=
  prove_lowU true false 0x330000000000cc target 0x1300000000008c [6, 53] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000000000_2 : LowU true 0xff000000000000 target 2 :=
  prove_lowU true true 0xff000000000000 target 0xec000000000000 [48, 49, 52] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0000000000cc_2 : LowU true 0xcc0000000000cc target 2 :=
  prove_lowU true true 0xcc0000000000cc target 0xcc000000000040 [2, 3, 7] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_ff0000000000cc_5_0 : List Nat := [0x840860800942880, 0xa1001960800842, 0x210a1021820022, 0x861003920022820, 0x3860023923023, 0x8008c0020023820, 0x8408008c0800840, 0x208200208c0800, 0x8008c0800840023, 0x8408008c0800800, 0x218e10220e0023, 0x228e20210e0]
def trace_ff0000000000cc_5 : List Nat := trace_ff0000000000cc_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff0000000000cc_5 : LowU true 0xff0000000000cc target 5 :=
  prove_lowU_T true false 0xff0000000000cc target 0x1300000000008c [6, 50, 51, 53, 54, 55] [0x40, 0x4000000000000, 0x8000000000000, 0x20000000000000, 0x40000000000000, 0x80000000000000] [0x330000000000cc, 0xff000000000000, 0xcc0000000000cc] [4, 2, 2] 4 trace_ff0000000000cc_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_330000000000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_ff000000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_cc0000000000cc_2⟩, True.intro⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa0000008800cc_4 : LowU true 0xaa0000008800cc target 4 :=
  prove_lowU true false 0xaa0000008800cc target 0x200000008008c [6, 23, 51, 53, 55] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55000000cc00cc_4 : LowU true 0x55000000cc00cc target 4 :=
  prove_lowU true false 0x55000000cc00cc target 0x110000000c008c [6, 22, 23, 50, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000880088_4 : LowU true 0xff000000880088 target 4 :=
  prove_lowU true false 0xff000000880088 target 0x13000000080088 [23, 50, 51, 53, 54, 55] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_bb000000880088_4 : LowU true 0xbb000000880088 target 4 :=
  prove_lowU true false 0xbb000000880088 target 0x13000000080088 [23, 51, 53, 55] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000000cc00cc_4 : LowU true 0xf000000cc00cc target 4 :=
  prove_lowU true false 0xf000000cc00cc target 0x30000000c008c [6, 22, 23, 50, 51] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f3000000c000c0_4 : LowU true 0xf3000000c000c0 target 4 :=
  prove_lowU true true 0xf3000000c000c0 target 0xe0000000c00040 [7, 48, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_77000000440044_4 : LowU true 0x77000000440044 target 4 :=
  prove_lowU true false 0x77000000440044 target 0x13000000040004 [6, 22, 50, 53, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0000000c000cc_4 : LowU true 0xf0000000c000cc target 4 :=
  prove_lowU true true 0xf0000000c000cc target 0xe0000000c00040 [2, 3, 7, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33000000cc00cc_4 : LowU true 0x33000000cc00cc target 4 :=
  prove_lowU true false 0x33000000cc00cc target 0x130000000c008c [6, 22, 23, 53] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_ff000000cc00cc_6_0 : List Nat := [0x8c010b001800044, 0x18d1c83cb10410b, 0x820c228b8c02c1, 0x94080084028b40b, 0x140e0491cd186, 0x18f3a300a300060, 0x8c0386104106344, 0x30c30820c228c, 0x4618d18618d1a2, 0x3ce8c58c028c181, 0x3258e300e18d1c8, 0x91cd18208308a]
def trace_ff000000cc00cc_6 : List Nat := trace_ff000000cc00cc_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000cc00cc_6 : LowU true 0xff000000cc00cc target 6 :=
  prove_lowU_T true false 0xff000000cc00cc target 0x130000000c008c [6, 22, 23, 50, 51, 53, 54, 55] [0x40, 0x400000, 0x800000, 0x4000000000000, 0x8000000000000, 0x20000000000000, 0x40000000000000, 0x80000000000000] [0xff000000cc0000, 0xfa000000c800c8, 0xf5000000c400c4, 0xff0000000000cc, 0xff000000000000, 0xaa0000008800cc, 0x55000000cc00cc, 0xff000000880088, 0xbb000000880088, 0xf000000cc00cc, 0xf0000000c000c0, 0xf3000000c000c0, 0x77000000440044, 0xf0000000c000cc, 0x33000000cc00cc, 0x330000000000cc] [4, 5, 5, 5, 2, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4] 5 trace_ff000000cc00cc_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000cc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_fa000000c800c8_5⟩, ⟨⟨by decide, by decide, by decide, f_f5000000c400c4_5⟩, ⟨⟨by decide, by decide, by decide, f_ff0000000000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_ff000000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_aa0000008800cc_4⟩, ⟨⟨by decide, by decide, by decide, f_55000000cc00cc_4⟩, ⟨⟨by decide, by decide, by decide, f_ff000000880088_4⟩, ⟨⟨by decide, by decide, by decide, f_bb000000880088_4⟩, ⟨⟨by decide, by decide, by decide, f_f000000cc00cc_4⟩, ⟨⟨by decide, by decide, by decide, f_f0000000c000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_f3000000c000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_77000000440044_4⟩, ⟨⟨by decide, by decide, by decide, f_f0000000c000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_33000000cc00cc_4⟩, ⟨⟨by decide, by decide, by decide, f_330000000000cc_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00cc00_3 : LowU true 0xc00cc00 target 3 :=
  prove_lowU true false 0xc00cc00 target 0x4008c00 [14, 27] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0000000c00cc00_5 : LowU true 0xf0000000c00cc00 target 5 :=
  prove_lowU true false 0xf0000000c00cc00 target 0x100000004008c00 [14, 27, 57, 58, 59] [0xc00cc00] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00cc00_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
