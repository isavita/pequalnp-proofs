import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33330000_3 : LowU true 0x33330000 target 3 :=
  prove_lowU true false 0x33330000 target 0x11030000 [20, 21, 25, 29] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
