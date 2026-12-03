import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_330000003300_4 : LowU true 0x330000003300 target 4 :=
  prove_lowU true false 0x330000003300 target 0x130000002300 [12, 45] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
