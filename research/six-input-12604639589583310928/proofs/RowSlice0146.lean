import RowSlice0145

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_aaaacccc8888_7_0 : List Nat := [0xc1043000043800, 0x8001a2880120800, 0x8e08001228401a0, 0x800160800161840, 0x18800409408e1, 0x43062001840061, 0x800880800800043, 0x800800880880800, 0x62001800840840, 0x61001181840044, 0x68001141880061, 0x51a0020120001, 0x9000601a0005122, 0x9000410449c0046, 0x147145140940045, 0x478808801c1141, 0xc60e0003043041, 0xc50e0003103800, 0x419000008c3800, 0x46061001101880, 0x45062001841840, 0x1101900043042, 0x1981900046064, 0x800043042045064, 0x144880146800804, 0x800884840806800, 0x886880804800806, 0x800805800863800, 0x900043845840823, 0x61001101880041, 0x62001841840046, 0x880043800000045, 0x840046064001101, 0x82045062001981, 0x20120002041880, 0x1a00051220051a0, 0x1a1001041122020, 0x162001041861001, 0x900044064001041, 0x900066064001181, 0x120001065001141, 0x51220051a0020, 0x9c00469000601a0, 0x940045900041044, 0x1411411470c50c0, 0x478808801c1141, 0x41]
def trace_aaaacccc8888_7 : List Nat := trace_aaaacccc8888_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaacccc8888_7 : LowU true 0xaaaacccc8888 target 7 :=
  prove_lowU_T true false 0xaaaacccc8888 target 0x202440c8888 [22, 23, 27, 31, 35, 37, 39, 43, 45, 47] [0x400000, 0x800000, 0x8000000, 0x80000000, 0x800000000, 0x2000000000, 0x8000000000, 0x80000000000, 0x200000000000, 0x800000000000] [0xcccc0000, 0x8888cccc8888, 0xaaaa88888888, 0xaa00cc008800, 0xa0a0c0c0808, 0xaa00cc0088, 0xa0a0c0c08080] [3, 5, 5, 4, 4, 4, 3] 6 trace_aaaacccc8888_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_8888cccc8888_5⟩, ⟨⟨by decide, by decide, by decide, f_aaaa88888888_5⟩, ⟨⟨by decide, by decide, by decide, f_aa00cc008800_4⟩, ⟨⟨by decide, by decide, by decide, f_a0a0c0c0808_4⟩, ⟨⟨by decide, by decide, by decide, f_aa00cc0088_4⟩, ⟨⟨by decide, by decide, by decide, f_a0a0c0c08080_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fff00000ccc0000_5 : LowU true 0xfff00000ccc0000 target 5 :=
  prove_lowU true true 0xfff00000ccc0000 target 0xeec000008c00000 [18, 19, 26, 48, 49, 52, 56] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaa0aaa08880888_5 : LowU true 0xaaa0aaa08880888 target 5 :=
  prove_lowU true true 0xaaa0aaa08880888 target 0xaa808a808800000 [3, 7, 11, 19, 33, 41, 49] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00aa00cc0088_5 : LowU true 0xff00aa00cc0088 target 5 :=
  prove_lowU true true 0xff00aa00cc0088 target 0xec00a800c00000 [3, 7, 18, 19, 33, 48, 49, 52] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fff0aaa00000000_4 : LowU true 0xfff0aaa00000000 target 4 :=
  prove_lowU true true 0xfff0aaa00000000 target 0xeec08a800000000 [33, 41, 48, 49, 52, 56] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
