import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff000000000000_4 : LowU true 0xffff000000000000 target 4 :=
  prove_lowU true true 0xffff000000000000 target 0xaeec000000000000 [48, 49, 52, 56, 60, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
