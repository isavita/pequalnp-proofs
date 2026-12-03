import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444000044440000_3 : LowU true 0x4444000044440000 target 3 :=
  prove_lowU true false 0x4444000044440000 target 0x4000000044040000 [22, 50, 54, 58] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
