import RowSlice0003

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_44444400cccccc00_8_0 : List Nat := [0x12000310c12000d, 0x8c004c3238c0108, 0x141041121001063, 0x94028a1008e2880, 0x810880a0002302, 0x282382141042840, 0x40c4022002342, 0x3081810880a6023, 0x1a3008288303307, 0x246044223003840, 0xe032000728c880, 0x18088008cc8c0, 0x8c18c004604a062, 0x8c4800121061001, 0x8000823029402c4, 0x42840081082202, 0x82942940085041, 0x203108121000880, 0x880a6008223880, 0x8401cc206042202, 0x1888c88c0208288, 0x1cc8cc840246041, 0x181063061001]
def trace_44444400cccccc00_8 : List Nat := trace_44444400cccccc00_8_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44444400cccccc00_8 : LowU true 0x44444400cccccc00 target 8 :=
  prove_lowU_T true false 0x44444400cccccc00 target 0x40004000440c8c00 [14, 22, 23, 27, 31, 42, 50, 54, 58] [0x4000, 0x400000, 0x800000, 0x8000000, 0x80000000, 0x40000000000, 0x4000000000000, 0x40000000000000, 0x400000000000000] [0x44004400cc00cc00, 0xcccccc00, 0x44008888cc00, 0x4444440044444400, 0x44444400c0c0c000, 0x40444000c0ccc000, 0x40404400c0c0cc00, 0x44000000cc00, 0x40444000c0ccc00, 0x40404000c0c0c000, 0x40404000c8c8c800, 0x44440000cccc0000, 0x4444440088888800, 0x444444000c0c0c00] [6, 6, 6, 5, 6, 6, 6, 4, 6, 5, 6, 5, 6, 5] 7 trace_44444400cccccc00_8
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44004400cc00cc00_6⟩, ⟨⟨by decide, by decide, by decide, f_cccccc00_6⟩, ⟨⟨by decide, by decide, by decide, f_44008888cc00_6⟩, ⟨⟨by decide, by decide, by decide, f_4444440044444400_5⟩, ⟨⟨by decide, by decide, by decide, f_44444400c0c0c000_6⟩, ⟨⟨by decide, by decide, by decide, f_40444000c0ccc000_6⟩, ⟨⟨by decide, by decide, by decide, f_40404400c0c0cc00_6⟩, ⟨⟨by decide, by decide, by decide, f_44000000cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_40444000c0ccc00_6⟩, ⟨⟨by decide, by decide, by decide, f_40404000c0c0c000_5⟩, ⟨⟨by decide, by decide, by decide, f_40404000c8c8c800_6⟩, ⟨⟨by decide, by decide, by decide, f_44440000cccc0000_5⟩, ⟨⟨by decide, by decide, by decide, f_4444440088888800_6⟩, ⟨⟨by decide, by decide, by decide, f_444444000c0c0c00_5⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5500cc00cc00_7 : LowU true 0x5500cc00cc00 target 7 :=
  prove_lowU true false 0x5500cc00cc00 target 0x510044008c00 [14, 27, 31, 42] [0x4400cc00cc00] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400cc00cc00_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00cc00cc00_7 : LowU true 0xff00cc00cc00 target 7 :=
  prove_lowU true false 0xff00cc00cc00 target 0x530044008c00 [14, 27, 31, 42, 43, 45, 47] [0x5500cc00cc00] [7] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5500cc00cc00_7⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4000400c400c400_5 : LowU true 0x4000400c400c400 target 5 :=
  prove_lowU true false 0x4000400c400c400 target 0x44008400 [14, 31, 42, 58] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c400c400_4 : LowU true 0xc400c400 target 4 :=
  prove_lowU true false 0xc400c400 target 0x44008400 [14, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40004000c000c000_4 : LowU true 0x40004000c000c000 target 4 :=
  prove_lowU true false 0x40004000c000c000 target 0x4000400040008000 [14, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44004400c400c400_6 : LowU true 0x44004400c400c400 target 6 :=
  prove_lowU true false 0x44004400c400c400 target 0x4000400044008400 [14, 31, 42, 58] [0x4000400c400c400, 0x44004400c000c000, 0x4400440044004400, 0xc400c400, 0x40004000c000c000] [5, 5, 4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4000400c400c400_5⟩, ⟨⟨by decide, by decide, by decide, f_44004400c000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_4400440044004400_4⟩, ⟨⟨by decide, by decide, by decide, f_c400c400_4⟩, ⟨⟨by decide, by decide, by decide, f_40004000c000c000_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c400c400c400c400_6 : LowU true 0xc400c400c400c400 target 6 :=
  prove_lowU true false 0xc400c400c400c400 target 0x4000400044008400 [14, 31, 42, 47, 58, 63] [0x44004400c400c400] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44004400c400c400_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f500f500c400c400_7 : LowU true 0xf500f500c400c400 target 7 :=
  prove_lowU true false 0xf500f500c400c400 target 0x5100510044008400 [14, 31, 42, 45, 47, 58, 61, 63] [0xc400c400c400c400] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c400c400c400c400_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_300cf000000c000_6 : LowU true 0x300cf000000c000 target 6 :=
  prove_lowU true false 0x300cf000000c000 target 0x100430000008000 [14, 42, 43, 47, 57] [0xc0000000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_45004500c000c000_6 : LowU true 0x45004500c000c000 target 6 :=
  prove_lowU true false 0x45004500c000c000 target 0x4100410040008000 [14, 31, 42, 58] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00cc00c000c000_5 : LowU true 0xcc00cc00c000c000 target 5 :=
  prove_lowU true true 0xcc00cc00c000c000 target 0x8c008c0080004000 [15, 30, 46, 62] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cf000000c000_5 : LowU true 0xcf000000c000 target 5 :=
  prove_lowU true false 0xcf000000c000 target 0x430000008000 [14, 42, 43, 47] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4500cf004000c000_6 : LowU true 0x4500cf004000c000 target 6 :=
  prove_lowU true false 0x4500cf004000c000 target 0x4100430040008000 [14, 42, 43, 47, 58] [0xcf000000c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cf000000c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8a00cf008000c000_6 : LowU true 0x8a00cf008000c000 target 6 :=
  prove_lowU true true 0x8a00cf008000c000 target 0x8a008c0080004000 [15, 40, 41, 46] [0xcf000000c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cf000000c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8a008a00c000c000_5 : LowU true 0x8a008a00c000c000 target 5 :=
  prove_lowU true true 0x8a008a00c000c000 target 0x8a00880080004000 [15, 30, 41] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c300c300c000c000_5 : LowU true 0xc300c300c000c000 target 5 :=
  prove_lowU true false 0xc300c300c000c000 target 0x4100430040008000 [14, 31, 47, 57, 63] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000f00c000c000_5 : LowU true 0xf000f00c000c000 target 5 :=
  prove_lowU true true 0xf000f00c000c000 target 0xe000c0080004000 [15, 30, 40, 41, 56] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
