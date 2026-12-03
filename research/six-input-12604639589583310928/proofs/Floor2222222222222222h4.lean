import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222222222222222_4 : LowU true 0x2222222222222222 target 4 :=
  prove_lowU true false 0x2222222222222222 target 0x2020200022222 [21, 25, 29, 37, 45, 53, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
