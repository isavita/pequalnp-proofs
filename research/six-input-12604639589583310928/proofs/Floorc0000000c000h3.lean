import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000000c000_3 : LowU true 0xc0000000c000 target 3 :=
  prove_lowU true false 0xc0000000c000 target 0x400000008000 [14, 47] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
