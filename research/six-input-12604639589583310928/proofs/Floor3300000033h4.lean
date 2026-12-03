import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3300000033_4 : LowU true 0x3300000033 target 4 :=
  prove_lowU true false 0x3300000033 target 0x1300000023 [4, 37] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
