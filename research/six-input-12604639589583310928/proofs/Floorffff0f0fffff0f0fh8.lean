import InversionLower
import Floorffff0000ffff0000h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff0f0fffff0f0f_8 : LowU true 0xffff0f0fffff0f0f target 8 :=
  prove_lowU true false 0xffff0f0fffff0f0f target 0x51130303550f0f0f [20, 21, 22, 23, 25, 27, 29, 31, 34, 35, 42, 43, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0xffff0000ffff0000] [7] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff0000ffff0000_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
