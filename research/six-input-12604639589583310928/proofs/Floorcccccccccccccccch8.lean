import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccccccccccccccc_8 : LowU true 0xcccccccccccccccc target 8 :=
  prove_lowU true true 0xcccccccccccccccc target 0x8ccc8ccc88c04040 [2, 3, 7, 10, 11, 15, 18, 19, 26, 30, 46, 62] [0xcc00cc00cc00cc00] [7] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
