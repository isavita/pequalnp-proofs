import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5050505050505050_4 : LowU true 0x5050505050505050 target 4 :=
  prove_lowU true false 0x5050505050505050 target 0x5010501050000000 [4, 6, 12, 14, 20, 22, 38, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
