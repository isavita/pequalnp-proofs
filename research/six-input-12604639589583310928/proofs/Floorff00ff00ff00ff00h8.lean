import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00ff00ff00ff00_8 : LowU true 0xff00ff00ff00ff00 target 8 :=
  prove_lowU true false 0xff00ff00ff00ff00 target 0x510053005500af00 [12, 14, 25, 27, 29, 31, 42, 43, 45, 47, 57, 58, 59, 61, 63] [0xcc00cc00cc00cc00] [7] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
