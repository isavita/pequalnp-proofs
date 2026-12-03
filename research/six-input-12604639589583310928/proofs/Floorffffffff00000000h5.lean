import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffff00000000_5 : LowU true 0xffffffff00000000 target 5 :=
  prove_lowU true true 0xffffffff00000000 target 0xaeecacec00000000 [32, 33, 36, 40, 41, 44, 46, 48, 49, 52, 56, 60, 62] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
