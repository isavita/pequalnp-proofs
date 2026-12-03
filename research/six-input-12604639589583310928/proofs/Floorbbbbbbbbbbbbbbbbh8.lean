import InversionLower
import Floor3300330033003300h6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_bbbbbbbbbbbbbbbb_8 : LowU true 0xbbbbbbbbbbbbbbbb target 8 :=
  prove_lowU true false 0xbbbbbbbbbbbbbbbb target 0x11131313110babab [4, 12, 20, 21, 23, 25, 27, 29, 31, 35, 37, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 63] [0x3300330033003300] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3300330033003300_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
