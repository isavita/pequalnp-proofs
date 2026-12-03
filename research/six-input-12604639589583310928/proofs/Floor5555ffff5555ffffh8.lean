import InversionLower
import Floorff000000ff00h6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555ffff5555ffff_8 : LowU true 0x5555ffff5555ffff target 8 :=
  prove_lowU true false 0x5555ffff5555ffff target 0x511153135505afaf [4, 6, 12, 14, 20, 22, 34, 35, 37, 38, 39, 42, 43, 45, 47, 50, 54, 58] [0xff000000ff00] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000ff00_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
