import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc0000_3 : LowU true 0xcccc0000 target 3 :=
  prove_lowU true false 0xcccc0000 target 0x440c0000 [22, 23, 27, 31] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
