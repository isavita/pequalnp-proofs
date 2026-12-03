import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_eeeeeeeeeeeeeeee_9 : LowU true 0xeeeeeeeeeeeeeeee target 9 :=
  prove_lowU true true 0xeeeeeeeeeeeeeeee target 0xaeecacecaae04040 [1, 2, 3, 5, 7, 9, 10, 11, 13, 15, 17, 18, 19, 26, 30, 33, 41, 46, 49, 62] [0xcc00cc00cc00cc00] [7] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
