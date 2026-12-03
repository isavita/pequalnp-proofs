import InversionLower
import Floor3000000030h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33003300330033_5 : LowU true 0x33003300330033 target 5 :=
  prove_lowU true false 0x33003300330033 target 0x13001300030023 [4, 20, 21, 37, 53] [0x3000000030] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3000000030_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
