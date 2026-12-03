import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff0000000000_3 : LowU true 0xff0000000000 target 3 :=
  prove_lowU true false 0xff0000000000 target 0x530000000000 [42, 43, 45, 47] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
