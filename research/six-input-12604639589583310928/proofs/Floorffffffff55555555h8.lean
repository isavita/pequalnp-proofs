import InversionLower
import Floor5555555555555555h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffff55555555_8 : LowU true 0xffffffff55555555 target 8 :=
  prove_lowU true true 0xffffffff55555555 target 0xaeecacec00505050 [0, 2, 8, 10, 16, 18, 24, 26, 28, 30, 32, 33, 36, 40, 41, 44, 46, 48, 49, 52, 56, 60, 62] [0x5555555555555555] [7] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5555555555555555_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
