import InversionLower
import Floorf000f000h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffff_5 : LowU true 0xffffffff target 5 :=
  prove_lowU true false 0xffffffff target 0x550fafaf [4, 6, 12, 14, 20, 21, 22, 23, 25, 27, 29, 31] [0xf000f000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f000f000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
