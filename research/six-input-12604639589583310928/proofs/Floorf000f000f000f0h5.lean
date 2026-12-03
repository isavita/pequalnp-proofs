import InversionLower
import Floor3000000030h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000f000f000f0_5 : LowU true 0xf000f000f000f0 target 5 :=
  prove_lowU true true 0xf000f000f000f0 target 0xe000e000f00050 [5, 7, 36, 52] [0x3000000030] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3000000030_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
