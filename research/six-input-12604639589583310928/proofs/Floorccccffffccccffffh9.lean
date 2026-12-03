import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccccffffccccffff_9 : LowU true 0xccccffffccccffff target 9 :=
  prove_lowU true false 0xccccffffccccffff target 0x40005313440cafaf [4, 6, 12, 14, 22, 23, 27, 31, 34, 35, 37, 38, 39, 42, 43, 45, 47, 50, 51, 54, 55, 58, 59, 63] [0xcc00cc00cc00cc00] [7] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
