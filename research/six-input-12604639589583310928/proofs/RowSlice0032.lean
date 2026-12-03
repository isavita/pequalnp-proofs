import RowSlice0031

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00f000000000_2 : LowU true 0xaa00f000000000 target 2 :=
  prove_lowU true true 0xaa00f000000000 target 0xa800e000000000 [36, 49] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_aa00f0008800c0_6_0 : List Nat := [0x828a2002820002, 0x2160002040840, 0x41041085800080, 0x8800850a0002000, 0x418c0060002, 0x45840042160002, 0xa00020000c1041, 0x1840063001880, 0x80020000001161, 0x1840062002800, 0x5082800080021, 0x880880800800160, 0x18000a2002800, 0x820001041840063, 0x63840061840041, 0x22003020001, 0x810a0021020020, 0x1800063001, 0x28000a2020020, 0x41800063023022, 0x880023001840, 0x1000043042042, 0x8008400c1800061, 0x21020020020003, 0xa00020c28800a2, 0x600018408c0000, 0x1840041880043, 0x8800820c1840061, 0x830800010e3002, 0x1041044000880, 0x800061001840061, 0x610010c1840041, 0x42880880840, 0x840860800822800, 0x42042820800862, 0x400620010c1800, 0xc1082800084041, 0x800043880880, 0x8800e20010810a2, 0x210200008808a2, 0x220c10810a0021, 0x8828800810838a0, 0x10630030a0002, 0x410018c0043060, 0x400220020c2101, 0x620020c2800041, 0x43063001041041, 0xc1840063063001]
def trace_aa00f0008800c0_6 : List Nat := trace_aa00f0008800c0_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00f0008800c0_6 : LowU true 0xaa00f0008800c0 target 6 :=
  prove_lowU_T true true 0xaa00f0008800c0 target 0xa800e000800040 [7, 19, 36, 49] [0x80, 0x80000, 0x1000000000, 0x2000000000000] [0xf0000000c0, 0xaa00a000880080, 0x8800c0008800c0, 0xaa000000880000, 0xaa00f000000000] [3, 4, 3, 2, 2] 5 trace_aa00f0008800c0_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0000000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_aa00a000880080_4⟩, ⟨⟨by decide, by decide, by decide, f_8800c0008800c0_3⟩, ⟨⟨by decide, by decide, by decide, f_aa000000880000_2⟩, ⟨⟨by decide, by decide, by decide, f_aa00f000000000_2⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00f000000000_2 : LowU true 0xf00f000000000 target 2 :=
  prove_lowU true true 0xf00f000000000 target 0xc00e000000000 [36, 48, 49] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00c0000c00c0_2 : LowU true 0xc00c0000c00c0 target 2 :=
  prove_lowU true true 0xc00c0000c00c0 target 0xc00c000000040 [7, 18, 19] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_f00f0000c00c0_5_0 : List Nat := [0x60800041042840, 0x8000a00020c0800, 0x1840060001880, 0x800880800900060, 0x18800610010c0, 0xc2060001840060, 0x20022021003800, 0x8200230a1020024, 0x238200240a1024, 0x1841840043060, 0x1801800061061, 0xe00228610250e0, 0x25861022]
def trace_f00f0000c00c0_5 : List Nat := trace_f00f0000c00c0_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00f0000c00c0_5 : LowU true 0xf00f0000c00c0 target 5 :=
  prove_lowU_T true false 0xf00f0000c00c0 target 0x30010000c0080 [6, 37, 38, 39, 50, 51] [0x40, 0x2000000000, 0x4000000000, 0x8000000000, 0x4000000000000, 0x8000000000000] [0xf0000000c0, 0xf00f000000000, 0xc00c0000c00c0] [3, 2, 2] 4 trace_f00f0000c00c0_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0000000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_f00f000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_c00c0000c00c0_2⟩, True.intro⟩⟩⟩ (by decide +kernel)

end SixInput128114
