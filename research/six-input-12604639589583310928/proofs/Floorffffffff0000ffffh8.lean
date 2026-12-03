import InversionLower
import Floorff000000ff00h6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffff0000ffff_8 : LowU true 0xffffffff0000ffff target 8 :=
  prove_lowU true false 0xffffffff0000ffff target 0x511353130000afaf [4, 6, 12, 14, 34, 35, 37, 38, 39, 42, 43, 45, 47, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0xff000000ff00] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000ff00_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
