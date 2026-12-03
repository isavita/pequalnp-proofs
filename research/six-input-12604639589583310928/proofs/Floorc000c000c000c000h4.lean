import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000c000c000c000_4 : LowU true 0xc000c000c000c000 target 4 :=
  prove_lowU true false 0xc000c000c000c000 target 0x4000400040008000 [14, 31, 47, 63] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
