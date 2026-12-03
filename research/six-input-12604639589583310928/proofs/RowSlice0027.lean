import RowSlice0026

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000440000_4 : LowU true 0xff000000440000 target 4 :=
  prove_lowU true true 0xff000000440000 target 0xec000000400000 [18, 48, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404404004044040_4 : LowU true 0x404404004044040 target 4 :=
  prove_lowU true true 0x404404004044040 target 0x404004000004040 [18, 26, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc0c004044040_5 : LowU true 0xc0cc0c004044040 target 5 :=
  prove_lowU true true 0xc0cc0c004044040 target 0xc0c80c000004040 [18, 26, 46] [0x404404004044040] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_404404004044040_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
