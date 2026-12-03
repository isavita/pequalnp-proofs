import InversionLower
import Floor440000004400h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444444444444444_5 : LowU true 0x4444444444444444 target 5 :=
  prove_lowU true true 0x4444444444444444 target 0x444044400404040 [2, 10, 18, 26, 30, 46, 62] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
