import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffccccffffcccc_9 : LowU true 0xffffccccffffcccc target 9 :=
  prove_lowU true true 0xffffccccffffcccc target 0xaeec8cccaaf04040 [2, 3, 7, 10, 11, 15, 16, 17, 18, 19, 24, 26, 28, 30, 46, 48, 49, 52, 56, 60, 62] [0xcc00cc00cc00cc00] [7] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
