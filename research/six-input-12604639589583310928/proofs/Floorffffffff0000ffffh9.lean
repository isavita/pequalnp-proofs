import InversionLower
import Floorffff0000ffffh8

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffff0000ffff_9 : LowU true 0xffffffff0000ffff target 9 :=
  prove_lowU true false 0xffffffff0000ffff target 0x511353130000afaf [4, 6, 12, 14, 34, 35, 37, 38, 39, 42, 43, 45, 47, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0xffff0000ffff] [8] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff0000ffff_8⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
