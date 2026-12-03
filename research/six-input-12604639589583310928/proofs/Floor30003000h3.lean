import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_30003000_3 : LowU true 0x30003000 target 3 :=
  prove_lowU true false 0x30003000 target 0x10002000 [12, 29] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
