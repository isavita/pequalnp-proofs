import InversionLower
import Floor3333333333333333h8

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffff33333333_9 : LowU true 0xffffffff33333333 target 9 :=
  prove_lowU true true 0xffffffff33333333 target 0xaeecacec22301010 [0, 1, 5, 8, 9, 13, 16, 17, 24, 28, 32, 33, 36, 40, 41, 44, 46, 48, 49, 52, 56, 60, 62] [0x3333333333333333] [8] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3333333333333333_8⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
