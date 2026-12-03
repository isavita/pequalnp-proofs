import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0000000f0_4 : LowU true 0xf0000000f0 target 4 :=
  prove_lowU true true 0xf0000000f0 target 0xe000000050 [5, 7, 36] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
