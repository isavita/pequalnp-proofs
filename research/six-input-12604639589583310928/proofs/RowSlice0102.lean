import RowSlice0101

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_202727200000000_5_0 : List Nat := [0x800084082000880, 0x840800800800840, 0x18c08400e0003, 0x42041042000063, 0x8c0840840840041, 0x8808400e0003840, 0x8400a1002120004, 0x800840800880000, 0x630018c0800800, 0x840041043880000, 0x4880800800800, 0x8008400e0003120, 0x18c0120004880, 0x63]
def trace_202727200000000_5 : List Nat := trace_202727200000000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_202727200000000_5 : LowU true 0x202727200000000 target 5 :=
  prove_lowU_T true false 0x202727200000000 target 0x2521200000000 [37, 38, 45, 57] [0x2000000000, 0x4000000000, 0x200000000000, 0x200000000000000] [0x727200000000, 0x202323200000000, 0x202222200000000, 0x707000000000] [3, 3, 2, 2] 4 trace_202727200000000_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_727200000000_3⟩, ⟨⟨by decide, by decide, by decide, f_202323200000000_3⟩, ⟨⟨by decide, by decide, by decide, f_202222200000000_2⟩, ⟨⟨by decide, by decide, by decide, f_707000000000_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0a0a0a00000000_2 : LowU true 0xa0a0a0a00000000 target 2 :=
  prove_lowU true true 0xa0a0a0a00000000 target 0xa08080800000000 [33, 41, 49] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_20a32fa00000000_4 : LowU true 0x20a32fa00000000 target 4 :=
  prove_lowU true true 0x20a32fa00000000 target 0x20820e800000000 [33, 36, 41, 44, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0a0afa00000000_4 : LowU true 0xa0a0afa00000000 target 4 :=
  prove_lowU true true 0xa0a0afa00000000 target 0xa0808e800000000 [33, 36, 41, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a08fac800000000_4 : LowU true 0xa08fac800000000 target 4 :=
  prove_lowU true true 0xa08fac800000000 target 0xa08a8c800000000 [41, 44, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0a323200000000_4 : LowU true 0xa0a323200000000 target 4 :=
  prove_lowU true false 0xa0a323200000000 target 0x2121200000000 [37, 45, 51, 57, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a02fa3200000000_4 : LowU true 0xa02fa3200000000 target 4 :=
  prove_lowU true false 0xa02fa3200000000 target 0x2521200000000 [37, 43, 45, 47, 57, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a00fa0000000000_3 : LowU true 0xa00fa0000000000 target 3 :=
  prove_lowU true true 0xa00fa0000000000 target 0xa00a80000000000 [41, 44, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80ac8fa00000000_4 : LowU true 0x80ac8fa00000000 target 4 :=
  prove_lowU true true 0x80ac8fa00000000 target 0x80888e800000000 [33, 36, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0acaca00000000_4 : LowU true 0xa0acaca00000000 target 4 :=
  prove_lowU true true 0xa0acaca00000000 target 0xa0888c800000000 [33, 41, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0af0f000000000_4 : LowU true 0xa0af0f000000000 target 4 :=
  prove_lowU true true 0xa0af0f000000000 target 0xa08a0e000000000 [36, 44, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0a5a5a00000000_4 : LowU true 0xa0a5a5a00000000 target 4 :=
  prove_lowU true false 0xa0a5a5a00000000 target 0x2521200000000 [35, 38, 43, 51, 57, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a50fa00000000_3 : LowU true 0xa50fa00000000 target 3 :=
  prove_lowU true false 0xa50fa00000000 target 0x2501200000000 [35, 37, 38, 39, 51] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_a0afafa00000000_6_0 : List Nat := [0x8400420823c000f, 0xa30200030c32c0, 0x58c00c30cd082, 0x8000c30c1061325, 0xc30cd047041920, 0x4404108030a148, 0x420840c30c4, 0xc4082084082084, 0x413200058c00c3, 0x1011010600030c3, 0x4108c2852030c3, 0x1c104e0c30cd047, 0xa00010430c3341, 0x8e046190046180, 0x30a14888016200c, 0xe40092400a5001, 0x2493c00060ce249, 0x1492430c3264005, 0x8a0820c30c9900, 0xc230a1480a000c, 0xc285202]
def trace_a0afafa00000000_6 : List Nat := trace_a0afafa00000000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0afafa00000000_6 : LowU true 0xa0afafa00000000 target 6 :=
  prove_lowU_T true true 0xa0afafa00000000 target 0xa08a8e800000000 [33, 36, 41, 44, 46, 49] [0x200000000, 0x1000000000, 0x20000000000, 0x100000000000, 0x400000000000, 0x2000000000000] [0xa00fa5000000000, 0xfafa00000000, 0x202727200000000, 0xa0a0a0a00000000, 0x20a32fa00000000, 0xa0afa0000000000, 0xa0a0afa00000000, 0xa08fac800000000, 0xa0a323200000000, 0xa02fa3200000000, 0xa00fa0000000000, 0x80ac8fa00000000, 0xa0acaca00000000, 0xa0af0f000000000, 0xa0a5a5a00000000, 0xa50fa00000000] [5, 4, 5, 2, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 3] 5 trace_a0afafa00000000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a00fa5000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_fafa00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_202727200000000_5⟩, ⟨⟨by decide, by decide, by decide, f_a0a0a0a00000000_2⟩, ⟨⟨by decide, by decide, by decide, f_20a32fa00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a0afa0000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a0a0afa00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a08fac800000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a0a323200000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a02fa3200000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a00fa0000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_80ac8fa00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a0acaca00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a0af0f000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a0a5a5a00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a50fa00000000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaafafa00000000_6 : LowU true 0xaaaafafa00000000 target 6 :=
  prove_lowU true true 0xaaaafafa00000000 target 0xaaa8a8e800000000 [33, 36, 41, 44, 46, 49] [0xa0afafa00000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0afafa00000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800440088004400_4 : LowU true 0x8800440088004400 target 4 :=
  prove_lowU true true 0x8800440088004400 target 0x8800040088004000 [10, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
