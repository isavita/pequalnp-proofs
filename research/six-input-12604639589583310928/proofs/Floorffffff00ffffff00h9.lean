import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffff00ffffff00_9 : LowU true 0xffffff00ffffff00 target 9 :=
  prove_lowU true false 0xffffff00ffffff00 target 0x51135300550faf00 [12, 14, 20, 21, 22, 23, 25, 27, 29, 31, 42, 43, 45, 47, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0xcc00cc00cc00cc00] [7] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
