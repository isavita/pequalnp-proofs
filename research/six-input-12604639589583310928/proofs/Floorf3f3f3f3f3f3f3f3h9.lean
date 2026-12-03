import InversionLower
import Floor3333333333333333h8

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f3f3f3f3f3f3f3f3_9 : LowU true 0xf3f3f3f3f3f3f3f3 target 9 :=
  prove_lowU true false 0xf3f3f3f3f3f3f3f3 target 0x511353135103a3a3 [4, 6, 12, 14, 20, 21, 22, 23, 25, 29, 31, 37, 38, 39, 45, 47, 53, 54, 55, 57, 61, 63] [0x3333333333333333] [8] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3333333333333333_8⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
