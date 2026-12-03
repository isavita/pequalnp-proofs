import RowSlice0085

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000fcc0ccc0c_7 : LowU true 0xf000fcc0ccc0c target 7 :=
  prove_lowU true false 0xf000fcc0ccc0c target 0x30003440c8c0c [14, 27, 31, 34, 35, 50, 51] [0xc000c000] [3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f3000000c0_4 : LowU true 0xf3000000c0 target 4 :=
  prove_lowU true false 0xf3000000c0 target 0x1300000080 [6, 37, 38, 39] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7700000044_4 : LowU true 0x7700000044 target 4 :=
  prove_lowU true false 0x7700000044 target 0x1300000004 [6, 34, 37, 38] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa000000cc_4 : LowU true 0xaa000000cc target 4 :=
  prove_lowU true false 0xaa000000cc target 0x20000008c [6, 35, 37, 39] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0000000cc_4 : LowU true 0xf0000000cc target 4 :=
  prove_lowU true false 0xf0000000cc target 0x100000008c [6, 37, 38, 39] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f5000000c4_4 : LowU true 0xf5000000c4 target 4 :=
  prove_lowU true true 0xf5000000c4 target 0xe400000040 [2, 7, 32, 36] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33000000cc_4 : LowU true 0x33000000cc target 4 :=
  prove_lowU true false 0x33000000cc target 0x130000008c [6, 37] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000cc_5 : LowU true 0xff000000cc target 5 :=
  prove_lowU true false 0xff000000cc target 0x130000008c [6, 34, 35, 37, 38, 39] [0xf0000000c0, 0xf3000000c0, 0x7700000044, 0xaa000000cc, 0xf0000000cc, 0xf5000000c4, 0xfa000000c8, 0x33000000cc] [3, 4, 4, 4, 4, 4, 4, 4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0000000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_f3000000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_7700000044_4⟩, ⟨⟨by decide, by decide, by decide, f_aa000000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_f0000000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_f5000000c4_4⟩, ⟨⟨by decide, by decide, by decide, f_fa000000c8_4⟩, ⟨⟨by decide, by decide, by decide, f_33000000cc_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

def trace_f000f0c000c000_6_0 : List Nat := [0x801800041841840, 0x1060060002041, 0x62880041061061, 0x8600010418e2001, 0x61000001800020, 0x41041800800041, 0x840880041880880, 0x1880062001800, 0x200018c0880061, 0x1880060021023, 0x41000021820023, 0x61001060001800, 0x18c0062022001, 0x62001880060021, 0x60020021001800, 0x1880062001880, 0x41041800062000, 0x21001840041800, 0x60001840021861, 0x800061000001800, 0x840840060001041, 0x880041800062001, 0x1880062020001, 0x1800020820023, 0x880063001840061, 0x1840880062001, 0x62001062062, 0x1841840060060, 0x8e10218a10208e0, 0x10608a0021]
def trace_f000f0c000c000_6 : List Nat := trace_f000f0c000c000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000f0c000c000_6 : LowU true 0xf000f0c000c000 target 6 :=
  prove_lowU_T true true 0xf000f0c000c000 target 0xe000e080004000 [15, 30, 36, 52] [0x8000, 0x40000000, 0x1000000000, 0x10000000000000] [0xc000c000, 0x300030c000c000] [3, 4] 5 trace_f000f0c000c000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_300030c000c000_4⟩, True.intro⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5f00004c4c0000_5 : LowU true 0x5f00004c4c0000 target 5 :=
  prove_lowU true false 0x5f00004c4c0000 target 0x130000440c0000 [22, 27, 50, 51, 54] [0x4c4c0000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c4c0000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00aa00cc00cc_5 : LowU true 0xaa00aa00cc00cc target 5 :=
  prove_lowU true true 0xaa00aa00cc00cc target 0xa800a800c00040 [2, 3, 7, 18, 19, 33, 49] [0xaa000000cc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aa000000cc_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_77000044440000_5 : LowU true 0x77000044440000 target 5 :=
  prove_lowU true false 0x77000044440000 target 0x13000044040000 [22, 50, 53, 54] [0x77000000440000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_77000000440000_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
