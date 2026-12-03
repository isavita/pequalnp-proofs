import RowSlice0146

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0a0a0c0c0808_4 : LowU true 0xf0f0a0a0c0c0808 target 4 :=
  prove_lowU true false 0xf0f0a0a0c0c0808 target 0x1030202040c0808 [27, 35, 43, 50, 51, 57, 58, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc08880ccc0888_4 : LowU true 0xccc08880ccc0888 target 4 :=
  prove_lowU true true 0xccc08880ccc0888 target 0xccc088808c00000 [3, 7, 11, 18, 19, 26] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_333022200000000_3 : LowU true 0x333022200000000 target 3 :=
  prove_lowU true false 0x333022200000000 target 0x113020200000000 [37, 53, 57] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000a000c00080_3 : LowU true 0xf000a000c00080 target 3 :=
  prove_lowU true true 0xf000a000c00080 target 0xe000a000c00000 [7, 52] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc0888_3 : LowU true 0xccc0888 target 3 :=
  prove_lowU true false 0xccc0888 target 0x40c0888 [22, 23, 27] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_fff0aaa0ccc0888_7_0 : List Nat := [0x411200012a0001, 0x84024a800144800, 0xc488014a800244, 0x1808400ca8000c3, 0x880060001084282, 0x9800480600010c1, 0xa80208980940840, 0x2039c00a3023002, 0xa002020a3003083, 0xc1880060001002, 0x48046048060001, 0x188206940840800, 0x23002840208800, 0x2038800c80c60a3, 0x1880840a3003083, 0x2a30020a3008082, 0x60001082123002, 0x10c1141880049, 0x1201980043060, 0x25002061006061, 0x11e0020007, 0x43060020020025, 0xa0026026020001, 0x242245245087840, 0x1c10a5026002085, 0xa40079801c3, 0x1800800800840, 0x83089149147061, 0x1e6023026023002, 0x82149089149142, 0x1858c00c2940a00, 0x8c0205980209980, 0x163002263002189, 0xe6003183900082, 0x820838c00c20c8, 0x2086940088a00]
def trace_fff0aaa0ccc0888_7 : List Nat := trace_fff0aaa0ccc0888_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fff0aaa0ccc0888_7 : LowU true 0xfff0aaa0ccc0888 target 7 :=
  prove_lowU_T true true 0xfff0aaa0ccc0888 target 0xeec08a808c00000 [3, 7, 11, 18, 19, 26, 33, 41, 48, 49, 52, 56] [0x8, 0x80, 0x800, 0x40000, 0x80000, 0x4000000, 0x200000000, 0x20000000000, 0x1000000000000, 0x2000000000000, 0x10000000000000, 0x100000000000000] [0xfff00000ccc0000, 0xaaa0aaa08880888, 0xff00aa00cc0088, 0xfff0aaa00000000, 0xf0f0a0a0c0c0808, 0xccc08880ccc0888, 0xf000a000c000800, 0x333022200000000, 0xf000a000c00080, 0xccc0888] [5, 5, 5, 4, 4, 4, 3, 3, 3, 3] 6 trace_fff0aaa0ccc0888_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fff00000ccc0000_5⟩, ⟨⟨by decide, by decide, by decide, f_aaa0aaa08880888_5⟩, ⟨⟨by decide, by decide, by decide, f_ff00aa00cc0088_5⟩, ⟨⟨by decide, by decide, by decide, f_fff0aaa00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_f0f0a0a0c0c0808_4⟩, ⟨⟨by decide, by decide, by decide, f_ccc08880ccc0888_4⟩, ⟨⟨by decide, by decide, by decide, f_f000a000c000800_3⟩, ⟨⟨by decide, by decide, by decide, f_333022200000000_3⟩, ⟨⟨by decide, by decide, by decide, f_f000a000c00080_3⟩, ⟨⟨by decide, by decide, by decide, f_ccc0888_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cf008a0000000000_4 : LowU true 0xcf008a0000000000 target 4 :=
  prove_lowU true true 0xcf008a0000000000 target 0x8e00880000000000 [41, 56, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cfcf8a8a00000000_5 : LowU true 0xcfcf8a8a00000000 target 5 :=
  prove_lowU true true 0xcfcf8a8a00000000 target 0x8ecc888800000000 [33, 41, 48, 49, 56, 62] [0xcf008a0000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cf008a0000000000_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
