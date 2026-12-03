import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc0000cccc0000_4 : LowU true 0xcccc0000cccc0000 target 4 :=
  prove_lowU true true 0xcccc0000cccc0000 target 0x8ccc000088c00000 [18, 19, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
