import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_550000005500_4 : LowU true 0x550000005500 target 4 :=
  prove_lowU true false 0x550000005500 target 0x510000000500 [12, 14, 42] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
