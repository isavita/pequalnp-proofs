import InversionLower
import Floorffff000000000000h5

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffffaaaaaaaa_7 : LowU true 0xffffffffaaaaaaaa target 7 :=
  prove_lowU true true 0xffffffffaaaaaaaa target 0xaeecacecaaa00000 [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 32, 33, 36, 40, 41, 44, 46, 48, 49, 52, 56, 60, 62] [0xffff000000000000] [5] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff000000000000_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
