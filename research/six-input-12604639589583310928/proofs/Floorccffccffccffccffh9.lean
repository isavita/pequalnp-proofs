import InversionLower
import Floorcc00cc00cc00cc00h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccffccffccffccff_9 : LowU true 0xccffccffccffccff target 9 :=
  prove_lowU true true 0xccffccffccffccff target 0x8cec8cec88f04050 [0, 1, 2, 3, 5, 7, 10, 11, 15, 16, 17, 18, 19, 26, 30, 32, 33, 36, 46, 48, 49, 52, 62] [0xcc00cc00cc00cc00] [7] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00cc00cc00_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
