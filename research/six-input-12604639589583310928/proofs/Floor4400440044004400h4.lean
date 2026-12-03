import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400440044004400_4 : LowU true 0x4400440044004400 target 4 :=
  prove_lowU true false 0x4400440044004400 target 0x4000400044000400 [14, 42, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
