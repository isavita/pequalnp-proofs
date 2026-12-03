import InversionLower
import Floorff000000ffh6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55ff55ff55ff55ff_8 : LowU true 0x55ff55ff55ff55ff target 8 :=
  prove_lowU true false 0x55ff55ff55ff55ff target 0x51135113550f05af [4, 6, 12, 14, 20, 21, 22, 23, 34, 35, 37, 38, 39, 42, 50, 51, 53, 54, 55, 58] [0xff000000ff] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000ff_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
