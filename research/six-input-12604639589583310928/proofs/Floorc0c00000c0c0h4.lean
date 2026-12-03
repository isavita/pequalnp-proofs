import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c00000c0c0_4 : LowU true 0xc0c00000c0c0 target 4 :=
  prove_lowU true true 0xc0c00000c0c0 target 0x80c000004040 [7, 15, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
