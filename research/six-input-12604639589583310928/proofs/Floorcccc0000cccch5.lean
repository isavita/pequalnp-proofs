import InversionLower
import Floor440000004400h3

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc0000cccc_5 : LowU true 0xcccc0000cccc target 5 :=
  prove_lowU true true 0xcccc0000cccc target 0x8ccc00004040 [2, 3, 7, 10, 11, 15, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
