import InversionLower
import Floor440000004400h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555555555555555_6 : LowU true 0x5555555555555555 target 6 :=
  prove_lowU true false 0x5555555555555555 target 0x5111511155050505 [4, 6, 12, 14, 20, 22, 34, 38, 42, 50, 54, 58] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
