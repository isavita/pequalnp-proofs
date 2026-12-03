import InversionLower
import Floor30003000h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0f0fffffffff_7 : LowU true 0xf0f0f0fffffffff target 7 :=
  prove_lowU true false 0xf0f0f0fffffffff target 0x1030303550fafaf [4, 6, 12, 14, 20, 21, 22, 23, 25, 27, 29, 31, 34, 35, 42, 43, 50, 51, 57, 58, 59] [0x30003000] [3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30003000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
