import InversionLower
import Floor33333333h6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0f0fffffffff_8 : LowU true 0xf0f0f0fffffffff target 8 :=
  prove_lowU true false 0xf0f0f0fffffffff target 0x1030303550fafaf [4, 6, 12, 14, 20, 21, 22, 23, 25, 27, 29, 31, 34, 35, 42, 43, 50, 51, 57, 58, 59] [0x33333333] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_33333333_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
