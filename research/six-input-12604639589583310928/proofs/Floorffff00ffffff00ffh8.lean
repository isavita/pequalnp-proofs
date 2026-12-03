import InversionLower
import Floorff000000ffh6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff00ffffff00ff_8 : LowU true 0xffff00ffffff00ff target 8 :=
  prove_lowU true true 0xffff00ffffff00ff target 0xaeec00ecaaf00050 [0, 1, 2, 3, 5, 7, 16, 17, 18, 19, 24, 26, 28, 30, 32, 33, 36, 48, 49, 52, 56, 60, 62] [0xff000000ff] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000ff_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
