import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000f000_3 : LowU true 0xf000f000 target 3 :=
  prove_lowU true false 0xf000f000 target 0x5000a000 [12, 14, 29, 31] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
