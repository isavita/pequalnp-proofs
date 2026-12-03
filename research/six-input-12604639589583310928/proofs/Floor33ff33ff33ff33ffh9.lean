import InversionLower
import Floor3333333333333333h8

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33ff33ff33ff33ff_9 : LowU true 0x33ff33ff33ff33ff target 9 :=
  prove_lowU true false 0x33ff33ff33ff33ff target 0x11131313110f23af [4, 6, 12, 20, 21, 22, 23, 25, 29, 34, 35, 37, 38, 39, 45, 50, 51, 53, 54, 55, 57, 61] [0x3333333333333333] [8] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3333333333333333_8⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
