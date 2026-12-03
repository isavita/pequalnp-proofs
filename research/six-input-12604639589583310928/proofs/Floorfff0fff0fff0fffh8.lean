import InversionLower
import Floorff000000ffh6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fff0fff0fff0fff_8 : LowU true 0xfff0fff0fff0fff target 8 :=
  prove_lowU true false 0xfff0fff0fff0fff target 0x1130313050f0faf [4, 6, 20, 21, 22, 23, 25, 27, 34, 35, 37, 38, 39, 42, 43, 50, 51, 53, 54, 55, 57, 58, 59] [0xff000000ff] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000ff_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
