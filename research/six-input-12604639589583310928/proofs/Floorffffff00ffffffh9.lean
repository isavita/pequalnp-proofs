import InversionLower
import Floorffff0000ffffh8

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffff00ffffff_9 : LowU true 0xffffff00ffffff target 9 :=
  prove_lowU true false 0xffffff00ffffff target 0x135313000fafaf [4, 6, 12, 14, 20, 21, 22, 23, 34, 35, 37, 38, 39, 42, 43, 45, 47, 50, 51, 53, 54, 55] [0xffff0000ffff] [8] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff0000ffff_8⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
