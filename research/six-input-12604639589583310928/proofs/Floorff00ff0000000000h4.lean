import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00ff0000000000_4 : LowU true 0xff00ff0000000000 target 4 :=
  prove_lowU true true 0xff00ff0000000000 target 0xae00ac0000000000 [40, 41, 44, 46, 56, 60, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
