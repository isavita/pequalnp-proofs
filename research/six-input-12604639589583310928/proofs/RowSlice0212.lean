import RowSlice0211

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222777700000000_6 : LowU true 0x2222777700000000 target 6 :=
  prove_lowU true false 0x2222777700000000 target 0x2531300000000 [34, 37, 38, 42, 45, 53, 57, 61] [0x2222770000000000, 0x2200770000000000, 0x2202770700000000, 0x2200775500000000, 0x2200774400000000, 0x2220777000000000, 0x777700000000, 0x2222666600000000, 0x2222727200000000, 0x2222707000000000, 0x202474700000000, 0x2222555500000000, 0x2222444400000000] [5, 4, 5, 5, 5, 5, 4, 5, 5, 4, 4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2222770000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2200770000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2202770700000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2200775500000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2200774400000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2220777000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_777700000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2222666600000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2222727200000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2222707000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_202474700000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2222555500000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2222444400000000_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222ffff00000000_6 : LowU true 0x2222ffff00000000 target 6 :=
  prove_lowU true true 0x2222ffff00000000 target 0x2220acec00000000 [32, 33, 36, 40, 41, 44, 46, 49] [0x2222777700000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2222777700000000_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
