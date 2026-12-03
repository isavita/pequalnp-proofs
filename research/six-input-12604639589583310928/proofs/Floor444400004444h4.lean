import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444400004444_4 : LowU true 0x444400004444 target 4 :=
  prove_lowU true true 0x444400004444 target 0x44400004040 [2, 10, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
