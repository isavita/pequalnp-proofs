import RowSlice0029

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff0000c0c0c0c0_7 : LowU true 0xffff0000c0c0c0c0 target 7 :=
  prove_lowU true true 0xffff0000c0c0c0c0 target 0xaeec000080c04040 [7, 15, 30, 48, 49, 52, 56, 60, 62] [0xc0c0c0c0, 0xffff000000000000, 0xff000000c000c000, 0xcfcf0000c0c0c0c0, 0xf0f00000c0c0c0c0] [4, 5, 5, 6, 5] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_ffff000000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_ff000000c000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_cfcf0000c0c0c0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_f0f00000c0c0c0c0_5⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
