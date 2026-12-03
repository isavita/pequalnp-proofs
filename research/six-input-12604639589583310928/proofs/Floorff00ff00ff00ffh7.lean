import InversionLower
import Floorff000000ffh6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00ff00ff00ff_7 : LowU true 0xff00ff00ff00ff target 7 :=
  prove_lowU true false 0xff00ff00ff00ff target 0x130013000f00af [4, 6, 20, 21, 22, 23, 34, 35, 37, 38, 39, 50, 51, 53, 54, 55] [0xff000000ff] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000ff_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
