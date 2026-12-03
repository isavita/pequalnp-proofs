import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5500000055_3 : LowU true 0x5500000055 target 3 :=
  prove_lowU true false 0x5500000055 target 0x1100000005 [4, 6, 34, 38] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
