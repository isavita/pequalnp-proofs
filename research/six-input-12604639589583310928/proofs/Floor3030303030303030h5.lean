import InversionLower
import Floor30003000h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3030303030303030_5 : LowU true 0x3030303030303030 target 5 :=
  prove_lowU true true 0x3030303030303030 target 0x2020202020301010 [5, 13, 28, 36, 44, 52, 60] [0x30003000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30003000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
