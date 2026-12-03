import InversionLower
import Floor33333333h6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff0000ffffffff_8 : LowU true 0xffff0000ffffffff target 8 :=
  prove_lowU true false 0xffff0000ffffffff target 0x51130000550fafaf [4, 6, 12, 14, 20, 21, 22, 23, 25, 27, 29, 31, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0x33333333] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_33333333_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
