import RowSlice0219

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3333ffff00000000_6 : LowU true 0x3333ffff00000000 target 6 :=
  prove_lowU true false 0x3333ffff00000000 target 0x1113531300000000 [34, 35, 37, 38, 39, 42, 43, 45, 47, 53, 57, 61] [0x3232fafa00000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3232fafa00000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0affff00000000_6 : LowU true 0xa0affff00000000 target 6 :=
  prove_lowU true true 0xa0affff00000000 target 0xa08acec00000000 [32, 33, 36, 40, 41, 44, 46, 49] [0xa0afafa00000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0afafa00000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaaffff00000000_6 : LowU true 0xaaaaffff00000000 target 6 :=
  prove_lowU true true 0xaaaaffff00000000 target 0xaaa8acec00000000 [32, 33, 36, 40, 41, 44, 46, 49] [0xa0affff00000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0affff00000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4747474700000000_5 : LowU true 0x4747474700000000 target 5 :=
  prove_lowU true false 0x4747474700000000 target 0x4103430300000000 [34, 38, 42, 50, 54, 57, 58] [0x4747000000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4747000000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7373737300000000_5 : LowU true 0x7373737300000000 target 5 :=
  prove_lowU true false 0x7373737300000000 target 0x5113531300000000 [37, 38, 45, 53, 54, 57, 61] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
