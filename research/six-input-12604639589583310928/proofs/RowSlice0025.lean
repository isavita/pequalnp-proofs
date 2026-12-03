import RowSlice0024

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4044404040444040_4 : LowU true 0x4044404040444040 target 4 :=
  prove_lowU true true 0x4044404040444040 target 0x44004000404040 [18, 30, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c000cc00c0_3 : LowU true 0xcc00c000cc00c0 target 3 :=
  prove_lowU true true 0xcc00c000cc00c0 target 0xcc00c000c00040 [7, 18, 19] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_c0ccc0c0c0ccc0c0_7_0 : List Nat := [0x87042081086082, 0x880145805800082, 0x30c3108145285, 0x18a1a40061a01a0, 0x104a062001246, 0x1ca1e0007063062, 0x1640020801e0007, 0x39069000c30a5, 0x1830820a0000066, 0x1c71c10411c118b]
def trace_c0ccc0c0c0ccc0c0_7 : List Nat := trace_c0ccc0c0c0ccc0c0_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0ccc0c0c0ccc0c0_7 : LowU true 0xc0ccc0c0c0ccc0c0 target 7 :=
  prove_lowU_T true true 0xc0ccc0c0c0ccc0c0 target 0x80cc80c080c04040 [7, 15, 18, 19, 30, 46, 62] [0x80, 0x8000, 0x40000, 0x80000, 0x40000000, 0x400000000000, 0x4000000000000000] [0xc0c0c0c0c0c0c0c0, 0xc0000c0ccc0c0, 0xccc0c000ccc0c0, 0xc0ccc000c0ccc000, 0xc0ccc0c0, 0xc0c00000c0c0, 0xc000c000c000c000, 0xcc0c0000cc0c0, 0xc00cc000c00cc000, 0x4044404040444040, 0xcc00c000cc00c0] [5, 6, 6, 6, 5, 4, 4, 5, 5, 4, 3] 6 trace_c0ccc0c0c0ccc0c0_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c0c0c0c0c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c0000c0ccc0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_ccc0c000ccc0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_c0ccc000c0ccc000_6⟩, ⟨⟨by decide, by decide, by decide, f_c0ccc0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_c000c000c000c000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc0c0000cc0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c00cc000c00cc000_5⟩, ⟨⟨by decide, by decide, by decide, f_4044404040444040_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00c000cc00c0_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c400c000c400c000_5 : LowU true 0xc400c000c400c000 target 5 :=
  prove_lowU true false 0xc400c000c400c000 target 0x4000400044008000 [14, 31, 47, 58, 63] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444c0c04444c0c0_6 : LowU true 0x4444c0c04444c0c0 target 6 :=
  prove_lowU true true 0x4444c0c04444c0c0 target 0x44480c000404040 [7, 15, 18, 26, 30, 46, 62] [0x4400c0004400c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400c0004400c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80c0c00080c0c0_5 : LowU true 0x80c0c00080c0c0 target 5 :=
  prove_lowU true true 0x80c0c00080c0c0 target 0x8080c000804040 [7, 15, 46] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8080c0c08080c0c0_5 : LowU true 0x8080c0c08080c0c0 target 5 :=
  prove_lowU true true 0x8080c0c08080c0c0 target 0x808080c080804040 [7, 15, 46] [0x80c0c00080c0c0] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_80c0c00080c0c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4040000c4c4c0c0_6 : LowU true 0x4040000c4c4c0c0 target 6 :=
  prove_lowU true true 0x4040000c4c4c0c0 target 0x404000080c04040 [7, 15, 18, 26, 30] [0xc0c0c0c0] [4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4044400040444000_4 : LowU true 0x4044400040444000 target 4 :=
  prove_lowU true false 0x4044400040444000 target 0x4000400040040000 [14, 22, 50, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_4444400044444000_5_0 : List Nat := [0x81020001820001, 0x210200028c0840, 0x28c08400a0020, 0x830a0024021020, 0x8400a1840081043, 0x8610049200020a3, 0x4860022922022, 0x60002063, 0x830830a0020020, 0x30830811028c0]
def trace_4444400044444000_5 : List Nat := trace_4444400044444000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444400044444000_5 : LowU true 0x4444400044444000 target 5 :=
  prove_lowU_T true false 0x4444400044444000 target 0x4000400044040000 [14, 22, 50, 54, 58] [0x4000, 0x400000, 0x4000000000000, 0x40000000000000, 0x400000000000000] [0x4444000044440000, 0x4400400044004000, 0x4044400040444000, 0x4040400040404000] [3, 3, 4, 2] 4 trace_4444400044444000_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000044440000_3⟩, ⟨⟨by decide, by decide, by decide, f_4400400044004000_3⟩, ⟨⟨by decide, by decide, by decide, f_4044400040444000_4⟩, ⟨⟨by decide, by decide, by decide, f_4040400040404000_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444404044444040_5 : LowU true 0x4444404044444040 target 5 :=
  prove_lowU true true 0x4444404044444040 target 0x444004000404040 [18, 26, 30, 46, 62] [0x4444400044444000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444400044444000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404c0c00404c0c0_5 : LowU true 0x404c0c00404c0c0 target 5 :=
  prove_lowU true true 0x404c0c00404c0c0 target 0x40480c000004040 [7, 15, 18, 26, 46] [0xc0c00000c0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c4c0c0c4c4c0c0_7 : LowU true 0xc4c4c0c0c4c4c0c0 target 7 :=
  prove_lowU true true 0xc4c4c0c0c4c4c0c0 target 0x84c480c080c04040 [7, 15, 18, 26, 30, 46, 62] [0xc0c0c0c0c0c0c0c0, 0xc400c000c400c000, 0x4444c0c04444c0c0, 0x8080c0c08080c0c0, 0xc0c00000c0c0, 0x4040000c4c4c0c0, 0xc4c4c0c0, 0x4444404044444040, 0x404c0c00404c0c0] [5, 5, 6, 5, 4, 6, 5, 5, 5] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c0c0c0c0c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c400c000c400c000_5⟩, ⟨⟨by decide, by decide, by decide, f_4444c0c04444c0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_8080c0c08080c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_4040000c4c4c0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_c4c4c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_4444404044444040_5⟩, ⟨⟨by decide, by decide, by decide, f_404c0c00404c0c0_5⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5500f0004400c000_6 : LowU true 0x5500f0004400c000 target 6 :=
  prove_lowU true false 0x5500f0004400c000 target 0x5100500044008000 [14, 45, 47, 58] [0x4400c0004400c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400c0004400c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c040c000c040c000_5 : LowU true 0xc040c000c040c000 target 5 :=
  prove_lowU true true 0xc040c000c040c000 target 0x8040800080404000 [15, 30, 46, 62] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c040c040c040c040_5 : LowU true 0xc040c040c040c040 target 5 :=
  prove_lowU true true 0xc040c040c040c040 target 0x8040804080404040 [15, 30, 46, 62] [0xc040c000c040c000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c040c000c040c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0400000c040_4 : LowU true 0xc0400000c040 target 4 :=
  prove_lowU true true 0xc0400000c040 target 0x804000004040 [15, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
