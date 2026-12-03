import InversionLower
import Floorffff000000000000h5

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffff00000000_6 : LowU true 0xffffffff00000000 target 6 :=
  prove_lowU true true 0xffffffff00000000 target 0xaeecacec00000000 [32, 33, 36, 40, 41, 44, 46, 48, 49, 52, 56, 60, 62] [0xffff000000000000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff000000000000_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
