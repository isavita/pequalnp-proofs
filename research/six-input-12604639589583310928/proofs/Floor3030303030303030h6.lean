import InversionLower
import Floor3000000030h3
import Floor300000003000h3
import Floor30303030h4

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3030303030303030_6 : LowU true 0x3030303030303030 target 6 :=
  prove_lowU true true 0x3030303030303030 target 0x2020202020301010 [5, 13, 28, 36, 44, 52, 60] [0x3000000030, 0x300000003000, 0x30303030] [3, 3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3000000030_3⟩, ⟨⟨by decide, by decide, by decide, f_300000003000_3⟩, ⟨⟨by decide, by decide, by decide, f_30303030_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

end SixInput128114
