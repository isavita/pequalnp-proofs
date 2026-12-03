import InversionLower
import Floorff000000ffh6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaffaaffaaffaaff_8 : LowU true 0xaaffaaffaaffaaff target 8 :=
  prove_lowU true true 0xaaffaaffaaffaaff target 0xaaeca8ecaaf00050 [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 19, 32, 33, 36, 41, 48, 49, 52] [0xff000000ff] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000ff_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
