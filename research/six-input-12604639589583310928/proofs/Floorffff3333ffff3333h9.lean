import InversionLower
import Floor3333333333333333h8

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff3333ffff3333_9 : LowU true 0xffff3333ffff3333 target 9 :=
  prove_lowU true false 0xffff3333ffff3333 target 0x51131313550f2323 [4, 12, 20, 21, 22, 23, 25, 27, 29, 31, 37, 45, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0x3333333333333333] [8] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3333333333333333_8⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
