import RowSlice0112

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_a00aa000c00cc00_6_0 : List Nat := [0x800120004040800, 0x8401a3020002084, 0x8808400821a1006, 0x81064024001880, 0x8001448c0041900, 0x1608008848408a0, 0x80800082084840, 0x42046046046000, 0x20004104044042, 0x42040020020020, 0x1081181181181, 0x24001800104122, 0x81900081064, 0x62062001141800, 0x10c10810818c0, 0x62000880063060, 0x800900840081800, 0x2880162005800, 0x8c00640010c0163, 0x8000a0002840840, 0x22840805800822, 0x9000a1001800043, 0x8401429000a1002, 0x400a40a0002842, 0x101042046046046, 0x20020024022001, 0x11010c1101040, 0x9000a10029000a1, 0x62001141840042, 0x1081081900062, 0x840022001062, 0x880045060001880, 0x900042082122001, 0x800045000041900, 0x42061001880800, 0x5000041900900, 0x42041141145162, 0x5024001081141, 0x41041141145162, 0x41045900041900, 0x410a4002]
def trace_a00aa000c00cc00_6 : List Nat := trace_a00aa000c00cc00_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a00aa000c00cc00_6 : LowU true 0xa00aa000c00cc00 target 6 :=
  prove_lowU_T true true 0xa00aa000c00cc00 target 0xa00a80008004000 [10, 11, 15, 26, 41] [0x400, 0x800, 0x8000, 0x4000000, 0x20000000000] [0xc00cc00, 0xaa000000cc00, 0x80088000c00cc00, 0xa00aa0008008800, 0xa000a000c000c00, 0xa00aa0000000000] [3, 4, 4, 3, 3, 2] 5 trace_a00aa000c00cc00_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00cc00_3⟩, ⟨⟨by decide, by decide, by decide, f_aa000000cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_80088000c00cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_a00aa0008008800_3⟩, ⟨⟨by decide, by decide, by decide, f_a000a000c000c00_3⟩, ⟨⟨by decide, by decide, by decide, f_a00aa0000000000_2⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00ccc00c000c00_5 : LowU true 0xc00ccc00c000c00 target 5 :=
  prove_lowU true true 0xc00ccc00c000c00 target 0xc008cc008000000 [10, 11, 26, 46] [0xc00cc000c000c00] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00cc000c000c00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c00000c0c0000_2 : LowU true 0xc0c00000c0c0000 target 2 :=
  prove_lowU true true 0xc0c00000c0c0000 target 0xc0c000008000000 [18, 19, 26] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0c0c_2 : LowU true 0xc0c0c0c target 2 :=
  prove_lowU true false 0xc0c0c0c target 0x40c0c0c [27] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc00000c0c_3 : LowU true 0xcccc00000c0c target 3 :=
  prove_lowU true true 0xcccc00000c0c target 0x8ccc00000000 [2, 3, 10, 11, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0ccccc0c0c0000_4 : LowU true 0xc0ccccc0c0c0000 target 4 :=
  prove_lowU true true 0xc0ccccc0c0c0000 target 0xc0c8ccc08000000 [18, 19, 26, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c00c0c0c0c_4 : LowU true 0xc0c00c0c0c0c target 4 :=
  prove_lowU true false 0xc0c00c0c0c0c target 0x4000040c0c0c [27, 38, 39, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404c4c404040404_3 : LowU true 0x404c4c404040404 target 3 :=
  prove_lowU true true 0x404c4c404040404 target 0x40484c400000000 [2, 10, 18, 26, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404444404040404_2 : LowU true 0x404444404040404 target 2 :=
  prove_lowU true false 0x404444404040404 target 0x400004040404 [34, 38, 42, 50, 58] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_808888808080808_2 : LowU true 0x808888808080808 target 2 :=
  prove_lowU true true 0x808888808080808 target 0x808888808000000 [3, 11, 19] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
