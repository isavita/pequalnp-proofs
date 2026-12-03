import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55000000550000_3 : LowU true 0x55000000550000 target 3 :=
  prove_lowU true false 0x55000000550000 target 0x11000000050000 [20, 22, 50, 54] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
