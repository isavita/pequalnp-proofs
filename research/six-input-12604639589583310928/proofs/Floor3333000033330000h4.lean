import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3333000033330000_4 : LowU true 0x3333000033330000 target 4 :=
  prove_lowU true false 0x3333000033330000 target 0x1113000011030000 [20, 21, 25, 29, 53, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
