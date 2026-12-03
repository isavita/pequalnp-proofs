import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff00000000_4 : LowU true 0xffff00000000 target 4 :=
  prove_lowU true true 0xffff00000000 target 0xacec00000000 [32, 33, 36, 40, 41, 44, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
