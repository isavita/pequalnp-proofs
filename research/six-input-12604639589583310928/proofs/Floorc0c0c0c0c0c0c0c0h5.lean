import InversionLower
import Floorc000c000h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0c0c0c0c0c0c0_5 : LowU true 0xc0c0c0c0c0c0c0c0 target 5 :=
  prove_lowU true true 0xc0c0c0c0c0c0c0c0 target 0x80c080c080c04040 [7, 15, 30, 46, 62] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
