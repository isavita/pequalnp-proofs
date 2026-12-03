import InversionLower
import Floor30003000h3
import Floor300000003000h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3300330033003300_6 : LowU true 0x3300330033003300 target 6 :=
  prove_lowU true false 0x3300330033003300 target 0x1100130011002300 [12, 25, 29, 45, 57, 61] [0x30003000, 0x300000003000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30003000_3⟩, ⟨⟨by decide, by decide, by decide, f_300000003000_3⟩, True.intro⟩⟩ (by decide +kernel)

end SixInput128114
