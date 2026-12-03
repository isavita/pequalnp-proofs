import RowSlice0155

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff0000004400_5 : LowU true 0xff0000004400 target 5 :=
  prove_lowU true false 0xff0000004400 target 0x530000000400 [14, 42, 43, 45, 47] [0x770000004400] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_770000004400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc00004444_5 : LowU true 0xcccc00004444 target 5 :=
  prove_lowU true true 0xcccc00004444 target 0x8ccc00004040 [2, 10, 46] [0x444400004444] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
