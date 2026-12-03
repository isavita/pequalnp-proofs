import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffaaffaaffaaffaa_9 : LowU true 0xffaaffaaffaaffaa target 9 :=
  prove_lowU true false 0xffaaffaaffaaffaa target 0x51025302550aafaa [12, 14, 21, 23, 25, 27, 29, 31, 35, 37, 39, 42, 43, 45, 47, 51, 53, 55, 57, 58, 59, 61, 63] [0xcc00cc00cc00cc00] [7] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
