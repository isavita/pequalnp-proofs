import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff33ff33ff33ff33_9 : LowU true 0xff33ff33ff33ff33 target 9 :=
  prove_lowU true false 0xff33ff33ff33ff33 target 0x511353135503af23 [4, 12, 14, 20, 21, 25, 27, 29, 31, 37, 42, 43, 45, 47, 53, 57, 58, 59, 61, 63] [0xcc00cc00cc00cc00] [7] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
