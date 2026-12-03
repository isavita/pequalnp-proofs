import InversionLower
import Floor3030303030303030h6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0f0f0f0f0f0f0_7 : LowU true 0xf0f0f0f0f0f0f0f0 target 7 :=
  prove_lowU true true 0xf0f0f0f0f0f0f0f0 target 0xa0e0a0e0a0f05050 [5, 7, 13, 15, 28, 30, 36, 44, 46, 52, 60, 62] [0x3030303030303030] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3030303030303030_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
