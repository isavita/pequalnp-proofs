import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00cc00_4 : LowU true 0xcc00cc00 target 4 :=
  prove_lowU true false 0xcc00cc00 target 0x44008c00 [14, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
