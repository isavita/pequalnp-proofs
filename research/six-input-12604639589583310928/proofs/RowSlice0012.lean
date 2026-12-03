import RowSlice0011

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_ff00ff0088008800_6_0 : List Nat := [0xc60e0003041043, 0x840003840843800, 0x440410a0002, 0x41800800800840, 0x104208220008043, 0x222022025023008, 0x8800410410430c3, 0x4121008104201, 0xe2022025023020, 0x90c30c80c30c8, 0x421828000a10a1, 0x8800410440a2001, 0x800840242042002, 0xa00030c3800800, 0x78808c0880900, 0x10c30c71e2022, 0x281041980000024, 0xc3062001042182, 0x18a18a208248103, 0x162008101880041, 0x1a200818a18a880, 0x84283183023004, 0x2a30030c3202800, 0x8c0206880106286, 0x9648809469401e4, 0xc31c88c01c6880, 0x3]
def trace_ff00ff0088008800_6 : List Nat := trace_ff00ff0088008800_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00ff0088008800_6 : LowU true 0xff00ff0088008800 target 6 :=
  prove_lowU_T true true 0xff00ff0088008800 target 0xae00ac0088000000 [11, 15, 40, 41, 44, 46, 56, 60, 62] [0x800, 0x8000, 0x10000000000, 0x20000000000, 0x100000000000, 0x400000000000, 0x100000000000000, 0x1000000000000000, 0x4000000000000000] [0xff0088008800, 0xff0000008800, 0x7700770000000000, 0x3300330000000000, 0xdd00dd0088008800, 0xf000f0008000800, 0xaa00aa0088008800, 0xcc00cc0088008800, 0x5500550088008800, 0xf000f00080008000] [5, 4, 4, 2, 4, 3, 3, 3, 4, 2] 5 trace_ff00ff0088008800_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff0088008800_5⟩, ⟨⟨by decide, by decide, by decide, f_ff0000008800_4⟩, ⟨⟨by decide, by decide, by decide, f_7700770000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_3300330000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_dd00dd0088008800_4⟩, ⟨⟨by decide, by decide, by decide, f_f000f0008000800_3⟩, ⟨⟨by decide, by decide, by decide, f_aa00aa0088008800_3⟩, ⟨⟨by decide, by decide, by decide, f_cc00cc0088008800_3⟩, ⟨⟨by decide, by decide, by decide, f_5500550088008800_4⟩, ⟨⟨by decide, by decide, by decide, f_f000f00080008000_2⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaaaa0088888800_5 : LowU true 0xaaaaaa0088888800 target 5 :=
  prove_lowU true true 0xaaaaaa0088888800 target 0xaaa8a80088800000 [11, 15, 19, 41, 49] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_88888800_2 : LowU true 0x88888800 target 2 :=
  prove_lowU true false 0x88888800 target 0x88800 [23, 27, 31] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
