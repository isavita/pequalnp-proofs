import InversionLower
import Floorff000000ff00h6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff0000ffff_7 : LowU true 0xffff0000ffff target 7 :=
  prove_lowU true false 0xffff0000ffff target 0x53130000afaf [4, 6, 12, 14, 34, 35, 37, 38, 39, 42, 43, 45, 47] [0xff000000ff00] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000ff00_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
