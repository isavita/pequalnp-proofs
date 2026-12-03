import RowSlice0160

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_eeee000000000000_5 : LowU true 0xeeee000000000000 target 5 :=
  prove_lowU true true 0xeeee000000000000 target 0xaeec000000000000 [49, 62] [0x6666000000000000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666000000000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_555500000044_4 : LowU true 0x555500000044 target 4 :=
  prove_lowU true false 0x555500000044 target 0x511100000004 [6, 34, 38, 42] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0000000c0_4 : LowU true 0xf0f0000000c0 target 4 :=
  prove_lowU true true 0xf0f0000000c0 target 0xa0e000000040 [7, 36, 44, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
