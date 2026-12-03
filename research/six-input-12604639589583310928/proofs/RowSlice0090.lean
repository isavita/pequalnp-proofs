import RowSlice0089

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c0844004c084400_6 : LowU true 0x4c0844004c084400 target 6 :=
  prove_lowU true false 0x4c0844004c084400 target 0x4000400044080400 [14, 27, 42, 51, 58, 59] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4040444440404444_5 : LowU true 0x4040444440404444 target 5 :=
  prove_lowU true true 0x4040444440404444 target 0x40044400404040 [2, 10, 30, 46, 62] [0x4040440040404400] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4040440040404400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c40404c4c4040_6 : LowU true 0x4c4c40404c4c4040 target 6 :=
  prove_lowU true true 0x4c4c40404c4c4040 target 0xc4c004008404040 [18, 19, 26, 30, 46, 62] [0x4444404044444040] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444404044444040_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c4444_4 : LowU true 0x4c4c4444 target 4 :=
  prove_lowU true false 0x4c4c4444 target 0x440c0404 [6, 14, 22, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80800004c4c0000_4 : LowU true 0x80800004c4c0000 target 4 :=
  prove_lowU true false 0x80800004c4c0000 target 0x440c0000 [22, 27, 51, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80800004c4c4444_5 : LowU true 0x80800004c4c4444 target 5 :=
  prove_lowU true false 0x80800004c4c4444 target 0x440c0404 [6, 14, 22, 27, 51, 59] [0x80800004c4c0000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_80800004c4c0000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_808444408084444_5 : LowU true 0x808444408084444 target 5 :=
  prove_lowU true true 0x808444408084444 target 0x808044408004040 [2, 10, 19, 46] [0x444400004444] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, True.intro⟩ (by decide +kernel)

def trace_4c4c44444c4c4444_7_0 : List Nat := [0xc32200031c5147, 0x8c02410c30e6800, 0x9650021c5147040, 0x2260082082c2083, 0xc6104108041040, 0x1020850880cc8c0, 0x20920c082084184, 0x82106104082142, 0x9400410650e0002, 0xc61041200009a6, 0x20804b2010cc8c0, 0x104282085088980, 0x302082042081106, 0x14730082680024b, 0x1c00020a50021c5, 0x410e00080c7145, 0x85088048940049, 0x841841051c51c2, 0x63002082980082, 0x282085088201048, 0x82042081106104, 0x889888002e5002, 0x81106104282085, 0xe50e0002082042, 0xb]
def trace_4c4c44444c4c4444_7 : List Nat := trace_4c4c44444c4c4444_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c44444c4c4444_7 : LowU true 0x4c4c44444c4c4444 target 7 :=
  prove_lowU_T true true 0x4c4c44444c4c4444 target 0xc4c044408404040 [2, 10, 18, 19, 26, 30, 46, 62] [0x4, 0x400, 0x40000, 0x80000, 0x4000000, 0x40000000, 0x400000000000, 0x4000000000000000] [0x4444444444444444, 0x4c0844004c084400, 0x4c0044004c004400, 0x4040444440404444, 0x444400004444, 0x4c4c40404c4c4040, 0x4c4c00004c4c0000, 0x4c4c4444, 0x80800004c4c4444, 0x808444408084444, 0x4848404048484040, 0x4040404040404040] [5, 6, 5, 5, 4, 6, 5, 4, 5, 5, 5, 2] 6 trace_4c4c44444c4c4444_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444444444444444_5⟩, ⟨⟨by decide, by decide, by decide, f_4c0844004c084400_6⟩, ⟨⟨by decide, by decide, by decide, f_4c0044004c004400_5⟩, ⟨⟨by decide, by decide, by decide, f_4040444440404444_5⟩, ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, ⟨⟨by decide, by decide, by decide, f_4c4c40404c4c4040_6⟩, ⟨⟨by decide, by decide, by decide, f_4c4c00004c4c0000_5⟩, ⟨⟨by decide, by decide, by decide, f_4c4c4444_4⟩, ⟨⟨by decide, by decide, by decide, f_80800004c4c4444_5⟩, ⟨⟨by decide, by decide, by decide, f_808444408084444_5⟩, ⟨⟨by decide, by decide, by decide, f_4848404048484040_5⟩, ⟨⟨by decide, by decide, by decide, f_4040404040404040_2⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_440044004c084c08_6 : LowU true 0x440044004c084c08 target 6 :=
  prove_lowU true false 0x440044004c084c08 target 0x4000400044080c08 [14, 27, 42, 58] [0x4400440044004400] [4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400440044004400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444400004c4c0808_6 : LowU true 0x444400004c4c0808 target 6 :=
  prove_lowU true false 0x444400004c4c0808 target 0x40000000440c0808 [22, 27, 50, 54, 58] [0x444400004c4c0000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004c4c0000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404040404c004c00_5 : LowU true 0x404040404c004c00 target 5 :=
  prove_lowU true false 0x404040404c004c00 target 0x4000400044000c00 [14, 27, 38, 54] [0x4c004c00] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c004c00_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404040404c4c4c4c_5 : LowU true 0x404040404c4c4c4c target 5 :=
  prove_lowU true false 0x404040404c4c4c4c target 0x40004000440c0c0c [6, 14, 22, 27, 38, 54] [0x404040404c004c00] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_404040404c004c00_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444444440c0c0c0c_5 : LowU true 0x444444440c0c0c0c target 5 :=
  prove_lowU true false 0x444444440c0c0c0c target 0x40004000040c0c0c [27, 34, 38, 42, 50, 54, 58] [0x444400000c0c0000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400000c0c0000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c4c4c_4 : LowU true 0x4c4c4c4c target 4 :=
  prove_lowU true false 0x4c4c4c4c target 0x440c0c0c [6, 14, 22, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444408084c4c_5 : LowU true 0x444408084c4c target 5 :=
  prove_lowU true false 0x444408084c4c target 0x400000080c0c [6, 14, 27, 34, 38, 42] [0x444400004444] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4040404048484848_5 : LowU true 0x4040404048484848 target 5 :=
  prove_lowU true false 0x4040404048484848 target 0x4000400040080808 [6, 14, 22, 27, 38, 54] [0x48484848] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_48484848_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444400004c4c_4 : LowU true 0x444400004c4c target 4 :=
  prove_lowU true false 0x444400004c4c target 0x400000000c0c [6, 14, 34, 38, 42] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444444408080808_4 : LowU true 0x4444444408080808 target 4 :=
  prove_lowU true true 0x4444444408080808 target 0x444044408000000 [3, 11, 19, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
