import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_30003000300030_4 : LowU true 0x30003000300030 target 4 :=
  prove_lowU true true 0x30003000300030 target 0x20002000300010 [5, 36, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
