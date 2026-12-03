import InversionLower
import Floorffff0000ffff0000h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff5555ffff5555_8 : LowU true 0xffff5555ffff5555 target 8 :=
  prove_lowU true true 0xffff5555ffff5555 target 0xaeec0444aaf05050 [0, 2, 8, 10, 16, 17, 18, 19, 24, 26, 28, 30, 32, 36, 40, 44, 46, 48, 49, 52, 56, 60, 62] [0xffff0000ffff0000] [7] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff0000ffff0000_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
