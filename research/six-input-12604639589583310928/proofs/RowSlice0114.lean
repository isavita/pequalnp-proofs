import RowSlice0113

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_c0ccccc0c0c0c0c_6_0 : List Nat := [0x4580004208220a, 0x9e0020160007043, 0x9400c1261160020, 0x20000126001044, 0x1030470449c0067, 0x3419c0047107101, 0x479c49809e79c0, 0x8c48c0041121003, 0x20829400069c0, 0xc100004a186180, 0x4410b1e5001301, 0x1210010c194004c, 0x121021004004880, 0x10304424a10000c, 0x24d04c047106101, 0x80080088000004d, 0x2c49c0127004800, 0x460440411811c4, 0x9c19c004780004c, 0x25064001]
def trace_c0ccccc0c0c0c0c_6 : List Nat := trace_c0ccccc0c0c0c0c_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0ccccc0c0c0c0c_6 : LowU true 0xc0ccccc0c0c0c0c target 6 :=
  prove_lowU_T true true 0xc0ccccc0c0c0c0c target 0xc0c8ccc08000000 [2, 3, 10, 11, 18, 19, 26, 46] [0x4, 0x8, 0x400, 0x800, 0x40000, 0x80000, 0x4000000, 0x400000000000] [0xc00cc000c000c00, 0xcccc0c0c0c0c, 0xc00ccc00c000c00, 0xc0c00000c0c0000, 0xc0c0c0c, 0xcccc00000c0c, 0x808c8c808080808, 0xc0ccccc0c0c0000, 0xc0cc0c00c0c0000, 0xc0c00c0c0c0c, 0x404c4c404040404, 0x404444404040404, 0x808888808080808] [4, 5, 5, 2, 2, 3, 4, 4, 4, 4, 3, 2, 2] 5 trace_c0ccccc0c0c0c0c_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00cc000c000c00_4⟩, ⟨⟨by decide, by decide, by decide, f_cccc0c0c0c0c_5⟩, ⟨⟨by decide, by decide, by decide, f_c00ccc00c000c00_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0000_2⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c_2⟩, ⟨⟨by decide, by decide, by decide, f_cccc00000c0c_3⟩, ⟨⟨by decide, by decide, by decide, f_808c8c808080808_4⟩, ⟨⟨by decide, by decide, by decide, f_c0ccccc0c0c0000_4⟩, ⟨⟨by decide, by decide, by decide, f_c0cc0c00c0c0000_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c00c0c0c0c_4⟩, ⟨⟨by decide, by decide, by decide, f_404c4c404040404_3⟩, ⟨⟨by decide, by decide, by decide, f_404444404040404_2⟩, ⟨⟨by decide, by decide, by decide, f_808888808080808_2⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00cf0000000000_4 : LowU true 0xf00cf0000000000 target 4 :=
  prove_lowU true true 0xf00cf0000000000 target 0xe008c0000000000 [40, 41, 46, 56] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_300cf0000000000_4 : LowU true 0x300cf0000000000 target 4 :=
  prove_lowU true false 0x300cf0000000000 target 0x100430000000000 [42, 43, 47, 57] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_303cfcf00000000_5 : LowU true 0x303cfcf00000000 target 5 :=
  prove_lowU true false 0x303cfcf00000000 target 0x103430300000000 [34, 35, 38, 39, 42, 43, 47, 57] [0x300cf0000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_300cf0000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00cfc000000000_5 : LowU true 0xf00cfc000000000 target 5 :=
  prove_lowU true true 0xf00cfc000000000 target 0xe008cc000000000 [40, 41, 46, 56] [0xf00cf0000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f00cf0000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f000000000000_2 : LowU true 0xf0f000000000000 target 2 :=
  prove_lowU true true 0xf0f000000000000 target 0xe0c000000000000 [48, 49, 56] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_303030300000000_2 : LowU true 0x303030300000000 target 2 :=
  prove_lowU true false 0x303030300000000 target 0x103030300000000 [57] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cfcf00000000_3 : LowU true 0xcfcf00000000 target 3 :=
  prove_lowU true true 0xcfcf00000000 target 0x8ccc00000000 [32, 33, 40, 41, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0fc0c000000000_4 : LowU true 0xf0fc0c000000000 target 4 :=
  prove_lowU true true 0xf0fc0c000000000 target 0xe0c80c000000000 [46, 48, 49, 56] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_303c3c300000000_4 : LowU true 0x303c3c300000000 target 4 :=
  prove_lowU true false 0x303c3c300000000 target 0x103430300000000 [38, 39, 47, 57] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_505c5c500000000_3 : LowU true 0x505c5c500000000 target 3 :=
  prove_lowU true true 0x505c5c500000000 target 0x40484c400000000 [32, 40, 46, 48, 56] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_505454500000000_2 : LowU true 0x505454500000000 target 2 :=
  prove_lowU true false 0x505454500000000 target 0x101410100000000 [34, 38, 42, 50, 58] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0a8a8a00000000_2 : LowU true 0xa0a8a8a00000000 target 2 :=
  prove_lowU true true 0xa0a8a8a00000000 target 0xa08888800000000 [33, 41, 49] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
