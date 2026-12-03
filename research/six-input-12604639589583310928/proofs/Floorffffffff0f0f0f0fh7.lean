import InversionLower
import Floorffff000000000000h5

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffff0f0f0f0f_7 : LowU true 0xffffffff0f0f0f0f target 7 :=
  prove_lowU true false 0xffffffff0f0f0f0f target 0x51135313050f0f0f [25, 27, 34, 35, 37, 38, 39, 42, 43, 45, 47, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0xffff000000000000] [5] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff000000000000_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
