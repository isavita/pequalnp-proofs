import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000ff0000_4 : LowU true 0xff000000ff0000 target 4 :=
  prove_lowU true true 0xff000000ff0000 target 0xec000000f00000 [16, 17, 18, 19, 48, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
