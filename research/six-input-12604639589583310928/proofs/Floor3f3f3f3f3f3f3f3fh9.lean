import InversionLower
import Floor3333333333333333h8

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3f3f3f3f3f3f3f3f_9 : LowU true 0x3f3f3f3f3f3f3f3f target 9 :=
  prove_lowU true false 0x3f3f3f3f3f3f3f3f target 0x11131313150f2f2f [4, 12, 20, 21, 25, 27, 29, 34, 35, 37, 42, 43, 45, 50, 51, 53, 57, 58, 59, 61] [0x3333333333333333] [8] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3333333333333333_8⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
