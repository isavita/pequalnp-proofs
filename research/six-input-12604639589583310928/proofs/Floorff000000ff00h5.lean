import InversionLower
import Floor300000003000h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000ff00_5 : LowU true 0xff000000ff00 target 5 :=
  prove_lowU true false 0xff000000ff00 target 0x53000000af00 [12, 14, 42, 43, 45, 47] [0x300000003000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_300000003000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
