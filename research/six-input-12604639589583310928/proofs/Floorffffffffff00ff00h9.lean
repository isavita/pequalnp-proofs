import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffffff00ff00_9 : LowU true 0xffffffffff00ff00 target 9 :=
  prove_lowU true true 0xffffffffff00ff00 target 0xaeecacecaa005000 [8, 9, 10, 11, 13, 15, 24, 26, 28, 30, 32, 33, 36, 40, 41, 44, 46, 48, 49, 52, 56, 60, 62] [0xcc00cc00cc00cc00] [7] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
