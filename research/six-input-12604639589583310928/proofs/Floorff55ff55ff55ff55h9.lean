import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff55ff55ff55ff55_9 : LowU true 0xff55ff55ff55ff55 target 9 :=
  prove_lowU true false 0xff55ff55ff55ff55 target 0x511153115505af05 [4, 6, 12, 14, 20, 22, 25, 27, 29, 31, 34, 38, 42, 43, 45, 47, 50, 54, 57, 58, 59, 61, 63] [0xcc00cc00cc00cc00] [7] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
