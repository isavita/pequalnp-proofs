import RowSlice0119

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc004400cc004400_5 : LowU true 0xcc004400cc004400 target 5 :=
  prove_lowU true true 0xcc004400cc004400 target 0x8c00040088004000 [10, 26, 30, 46, 62] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_445500004400_5 : LowU true 0x445500004400 target 5 :=
  prove_lowU true false 0x445500004400 target 0x401100000400 [14, 34, 38, 42] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
