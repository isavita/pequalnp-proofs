import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_300000003000_3 : LowU true 0x300000003000 target 3 :=
  prove_lowU true false 0x300000003000 target 0x100000002000 [12, 45] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
