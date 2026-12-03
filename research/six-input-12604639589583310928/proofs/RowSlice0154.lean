import RowSlice0153

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000c000_5 : LowU true 0xff000000c000 target 5 :=
  prove_lowU true false 0xff000000c000 target 0x530000008000 [14, 42, 43, 45, 47] [0xcf000000c000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cf000000c000_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
