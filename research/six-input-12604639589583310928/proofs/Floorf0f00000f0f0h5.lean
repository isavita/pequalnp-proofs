import InversionLower
import Floor3000000030h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f00000f0f0_5 : LowU true 0xf0f00000f0f0 target 5 :=
  prove_lowU true true 0xf0f00000f0f0 target 0xa0e000005050 [5, 7, 13, 15, 36, 44, 46] [0x3000000030] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3000000030_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
