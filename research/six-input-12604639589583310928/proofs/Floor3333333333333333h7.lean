import InversionLower
import Floor3300330033003300h6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3333333333333333_7 : LowU true 0x3333333333333333 target 7 :=
  prove_lowU true false 0x3333333333333333 target 0x1113131311032323 [4, 12, 20, 21, 25, 29, 37, 45, 53, 57, 61] [0x3300330033003300] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3300330033003300_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
