import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_30303030_4 : LowU true 0x30303030 target 4 :=
  prove_lowU true true 0x30303030 target 0x20301010 [5, 13, 28] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
