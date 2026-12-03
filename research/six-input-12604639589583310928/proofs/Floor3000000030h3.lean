import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3000000030_3 : LowU true 0x3000000030 target 3 :=
  prove_lowU true false 0x3000000030 target 0x1000000020 [4, 37] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
