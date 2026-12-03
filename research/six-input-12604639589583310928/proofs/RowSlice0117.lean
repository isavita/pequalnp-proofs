import RowSlice0116

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_c0c44440c0c4444_6_0 : List Nat := [0x14a24096594028b, 0x14a10104c1458c0, 0x86084041345148, 0x8208000c1043302, 0x10104d145205280, 0x4100008294008b, 0x41049082182281, 0x3020860830c0003, 0x8c01452050c1043, 0x3412c036000b040, 0x30514814904104d, 0x38c0c3183082182, 0x4104d34a2c0003, 0x3a0960025820007, 0x1820c31cd965940, 0x86084041041082, 0xc1043302]
def trace_c0c44440c0c4444_6 : List Nat := trace_c0c44440c0c4444_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c44440c0c4444_6 : LowU true 0xc0c44440c0c4444 target 6 :=
  prove_lowU_T true true 0xc0c44440c0c4444 target 0xc0c044408004040 [2, 10, 18, 19, 26, 46] [0x4, 0x400, 0x40000, 0x80000, 0x4000000, 0x400000000000] [0x444400004444, 0xc0c44000c0c4400, 0xc0844000c084400, 0x44440c0c4444, 0xc0c44440c004400, 0xc0044400c004440, 0xc0044000c004400, 0xc0044000c0c4444, 0xc0c00000c0c0000, 0x40400c0c4444, 0xc0c44440c0c0000, 0x808404008084040, 0xc0c444408080000, 0x80800000c0c4444] [4, 5, 5, 5, 5, 5, 4, 5, 2, 4, 4, 4, 3, 3] 5 trace_c0c44440c0c4444_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c44000c0c4400_5⟩, ⟨⟨by decide, by decide, by decide, f_c0844000c084400_5⟩, ⟨⟨by decide, by decide, by decide, f_44440c0c4444_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c44440c004400_5⟩, ⟨⟨by decide, by decide, by decide, f_c0044400c004440_5⟩, ⟨⟨by decide, by decide, by decide, f_c0044000c004400_4⟩, ⟨⟨by decide, by decide, by decide, f_c0044000c0c4444_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0000_2⟩, ⟨⟨by decide, by decide, by decide, f_40400c0c4444_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c44440c0c0000_4⟩, ⟨⟨by decide, by decide, by decide, f_808404008084040_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c444408080000_3⟩, ⟨⟨by decide, by decide, by decide, f_80800000c0c4444_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
