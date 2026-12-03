import RowSlice0091

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5f5f000000000000_4 : LowU true 0x5f5f000000000000 target 4 :=
  prove_lowU true false 0x5f5f000000000000 target 0x5113000000000000 [50, 51, 54, 57, 58, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4f4f000000000000_4 : LowU true 0x4f4f000000000000 target 4 :=
  prove_lowU true true 0x4f4f000000000000 target 0xe4c000000000000 [48, 49, 56, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4f4f4f4f00000000_5 : LowU true 0x4f4f4f4f00000000 target 5 :=
  prove_lowU true true 0x4f4f4f4f00000000 target 0xe4c0c4c00000000 [32, 33, 40, 41, 46, 48, 49, 56, 62] [0x4f4f000000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4f4f000000000000_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
