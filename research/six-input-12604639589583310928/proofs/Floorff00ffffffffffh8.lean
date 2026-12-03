import InversionLower
import Floorff000000ffh6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00ffffffffff_8 : LowU true 0xff00ffffffffff target 8 :=
  prove_lowU true false 0xff00ffffffffff target 0x130013550fafaf [4, 6, 12, 14, 20, 21, 22, 23, 25, 27, 29, 31, 34, 35, 37, 38, 39, 50, 51, 53, 54, 55] [0xff000000ff] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000ff_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
