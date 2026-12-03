import InversionLower
import Floor3333333333333333h8

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3333ffff3333ffff_9 : LowU true 0x3333ffff3333ffff target 9 :=
  prove_lowU true false 0x3333ffff3333ffff target 0x111353131103afaf [4, 6, 12, 14, 20, 21, 25, 29, 34, 35, 37, 38, 39, 42, 43, 45, 47, 53, 57, 61] [0x3333333333333333] [8] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3333333333333333_8⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
