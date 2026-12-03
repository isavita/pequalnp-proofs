import RowSlice0221

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_eeeeeeee00000000_6 : LowU true 0xeeeeeeee00000000 target 6 :=
  prove_lowU true true 0xeeeeeeee00000000 target 0xaeecacec00000000 [33, 41, 46, 49, 62] [0x6666666600000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666666600000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0fffff00000000_6 : LowU true 0xf0fffff00000000 target 6 :=
  prove_lowU true true 0xf0fffff00000000 target 0xe0cacec00000000 [32, 33, 36, 40, 41, 44, 46, 48, 49, 56] [0xf0fcfcf00000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0fcfcf00000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000c0_4 : LowU true 0xff000000c0 target 4 :=
  prove_lowU true true 0xff000000c0 target 0xec00000040 [7, 32, 33, 36] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5f5f5f5f00000000_5 : LowU true 0x5f5f5f5f00000000 target 5 :=
  prove_lowU true false 0x5f5f5f5f00000000 target 0x5113531300000000 [34, 35, 38, 42, 43, 50, 51, 54, 57, 58, 59] [0x5f5f000000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5f5f000000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00cc0000c000c0_5 : LowU true 0xcc00cc0000c000c0 target 5 :=
  prove_lowU true true 0xcc00cc0000c000c0 target 0x8c008c0000c00040 [7, 46, 62] [0xc000c00000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c00000c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33003300c000c0_5 : LowU true 0x33003300c000c0 target 5 :=
  prove_lowU true false 0x33003300c000c0 target 0x13001300000080 [6, 22, 23, 37, 53] [0x30003000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30003000c000c0_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
