import InversionLower
import Floor30003000h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0f0f0f0f0f0f0_6 : LowU true 0xf0f0f0f0f0f0f0f0 target 6 :=
  prove_lowU true true 0xf0f0f0f0f0f0f0f0 target 0xa0e0a0e0a0f05050 [5, 7, 13, 15, 28, 30, 36, 44, 46, 52, 60, 62] [0x30003000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30003000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
