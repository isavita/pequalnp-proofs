import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3000300030003000_4 : LowU true 0x3000300030003000 target 4 :=
  prove_lowU true false 0x3000300030003000 target 0x1000100010002000 [12, 29, 45, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
