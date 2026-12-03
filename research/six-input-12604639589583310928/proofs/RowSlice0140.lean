import RowSlice0139

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_6666222200000000_6 : LowU true 0x6666222200000000 target 6 :=
  prove_lowU true true 0x6666222200000000 target 0x2664202000000000 [33, 41, 49, 62] [0x6666000000000000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666000000000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555000088880000_6 : LowU true 0x5555000088880000 target 6 :=
  prove_lowU true false 0x5555000088880000 target 0x5111000000080000 [23, 27, 31, 50, 54, 58] [0x4444000088880000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000088880000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444000088888888_6 : LowU true 0x4444000088888888 target 6 :=
  prove_lowU true false 0x4444000088888888 target 0x4000000000088888 [23, 27, 31, 50, 54, 58] [0x4444000088880000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000088880000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7700220000000000_4 : LowU true 0x7700220000000000 target 4 :=
  prove_lowU true false 0x7700220000000000 target 0x5100020000000000 [45, 57, 58, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4747000000000000_4 : LowU true 0x4747000000000000 target 4 :=
  prove_lowU true false 0x4747000000000000 target 0x4103000000000000 [50, 54, 57, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4747020200000000_5 : LowU true 0x4747020200000000 target 5 :=
  prove_lowU true false 0x4747020200000000 target 0x4103020200000000 [50, 54, 57, 58] [0x4747000000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4747000000000000_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
