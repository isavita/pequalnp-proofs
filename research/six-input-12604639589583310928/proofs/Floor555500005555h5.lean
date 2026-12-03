import InversionLower
import Floor440000004400h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_555500005555_5 : LowU true 0x555500005555 target 5 :=
  prove_lowU true false 0x555500005555 target 0x511100000505 [4, 6, 12, 14, 34, 38, 42] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
