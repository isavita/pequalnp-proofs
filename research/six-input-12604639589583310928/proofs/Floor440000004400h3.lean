import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_440000004400_3 : LowU true 0x440000004400 target 3 :=
  prove_lowU true false 0x440000004400 target 0x400000000400 [14, 42] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
