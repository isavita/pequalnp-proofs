import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555000055550000_4 : LowU true 0x5555000055550000 target 4 :=
  prove_lowU true false 0x5555000055550000 target 0x5111000055050000 [20, 22, 50, 54, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
