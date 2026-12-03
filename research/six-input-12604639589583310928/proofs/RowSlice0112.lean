import RowSlice0111

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_800cc000800cc00_5 : LowU true 0x800cc000800cc00 target 5 :=
  prove_lowU true true 0x800cc000800cc00 target 0x8008c0008004000 [10, 11, 15, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40044000c00cc00_5 : LowU true 0x40044000c00cc00 target 5 :=
  prove_lowU true false 0x40044000c00cc00 target 0x400004008c00 [14, 27, 42, 58] [0x44000000cc00] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44000000cc00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_400440004004400_3 : LowU true 0x400440004004400 target 3 :=
  prove_lowU true false 0x400440004004400 target 0x400004000400 [14, 42, 58] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00cc000c000c00_4 : LowU true 0xc00cc000c000c00 target 4 :=
  prove_lowU true true 0xc00cc000c000c00 target 0xc008c0008000000 [10, 11, 26, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0044000c004400_4 : LowU true 0xc0044000c004400 target 4 :=
  prove_lowU true true 0xc0044000c004400 target 0xc00040008004000 [10, 26, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00cc0008008800_3 : LowU true 0xc00cc0008008800 target 3 :=
  prove_lowU true true 0xc00cc0008008800 target 0xc008c0008000000 [11, 15, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_c00cc000c00cc00_6_0 : List Nat := [0x460408c010104a, 0x222880863840101, 0x401e40218a000c, 0x7800041281201, 0x63005145048040, 0x9001c91e30071c0, 0xc10410412c1047, 0x104a140864840, 0x10104a0000410a0, 0x46145141041048, 0x411c120180004a, 0x41000185145141, 0x2018c01cd1c11c1, 0x6145141201081, 0x900907800280063, 0x8008c0023009924, 0x41041041049800, 0x812c1041201081, 0x1301]
def trace_c00cc000c00cc00_6 : List Nat := trace_c00cc000c00cc00_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00cc000c00cc00_6 : LowU true 0xc00cc000c00cc00 target 6 :=
  prove_lowU_T true true 0xc00cc000c00cc00 target 0xc008c0008004000 [10, 11, 15, 26, 46] [0x400, 0x800, 0x8000, 0x4000000, 0x400000000000] [0xc0000000c000, 0x800cc000800cc00, 0xcc000c00cc00, 0xc0000c00cc00, 0x40044000c00cc00, 0xc00c0000c00c000, 0xc00cc00, 0x400440004004400, 0xc0000000c00cc00, 0xc00cc000c000c00, 0xc004c000c004c00, 0xc0044000c004400, 0xc00cc0008008800] [3, 5, 5, 5, 5, 5, 3, 3, 4, 4, 4, 4, 3] 5 trace_c00cc000c00cc00_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_800cc000800cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_cc000c00cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_c0000c00cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_40044000c00cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_c00c0000c00c000_5⟩, ⟨⟨by decide, by decide, by decide, f_c00cc00_3⟩, ⟨⟨by decide, by decide, by decide, f_400440004004400_3⟩, ⟨⟨by decide, by decide, by decide, f_c0000000c00cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_c00cc000c000c00_4⟩, ⟨⟨by decide, by decide, by decide, f_c004c000c004c00_4⟩, ⟨⟨by decide, by decide, by decide, f_c0044000c004400_4⟩, ⟨⟨by decide, by decide, by decide, f_c00cc0008008800_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_700770004004400_6 : LowU true 0x700770004004400 target 6 :=
  prove_lowU true false 0x700770004004400 target 0x100530004000400 [14, 42, 45, 57, 58] [0x770000004400] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_770000004400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_447700004444_6 : LowU true 0x447700004444 target 6 :=
  prove_lowU true false 0x447700004444 target 0x401300000404 [6, 14, 34, 37, 38, 42] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_777700004444_6 : LowU true 0x777700004444 target 6 :=
  prove_lowU true false 0x777700004444 target 0x531300000404 [6, 14, 34, 37, 38, 42, 45] [0x447700004444] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_447700004444_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80088000c00cc00_4 : LowU true 0x80088000c00cc00 target 4 :=
  prove_lowU true true 0x80088000c00cc00 target 0x800880008004000 [10, 11, 15, 26] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a00aa0008008800_3 : LowU true 0xa00aa0008008800 target 3 :=
  prove_lowU true true 0xa00aa0008008800 target 0xa00a80008000000 [11, 15, 41] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a000a000c000c00_3 : LowU true 0xa000a000c000c00 target 3 :=
  prove_lowU true false 0xa000a000c000c00 target 0x20004000c00 [27, 43, 57, 59] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a00aa0000000000_2 : LowU true 0xa00aa0000000000 target 2 :=
  prove_lowU true true 0xa00aa0000000000 target 0xa00a80000000000 [41] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
