import InversionLower
import Floorffff0000ffff0000h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffffffff0000_8 : LowU true 0xffffffffffff0000 target 8 :=
  prove_lowU true true 0xffffffffffff0000 target 0xaeecacecaaf00000 [16, 17, 18, 19, 24, 26, 28, 30, 32, 33, 36, 40, 41, 44, 46, 48, 49, 52, 56, 60, 62] [0xffff0000ffff0000] [7] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff0000ffff0000_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
