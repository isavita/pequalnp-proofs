import RowSlice0100

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_40408888c0c0_5_0 : List Nat := [0x800083082000840, 0x880800800800840, 0x18c0840120004, 0x42041042000063, 0x8c0880880880041, 0x840840120004880, 0x8800a20020e0003, 0x800840800840000, 0x630018c0800800, 0x840041044840000, 0x3840800800800, 0x8008401200040e0, 0x18c00e0003840, 0x63]
def trace_40408888c0c0_5 : List Nat := trace_40408888c0c0_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40408888c0c0_5 : LowU true 0x40408888c0c0 target 5 :=
  prove_lowU_T true true 0x40408888c0c0 target 0x4088804040 [7, 15, 19, 46] [0x80, 0x8000, 0x80000, 0x400000000000] [0x8888c0c0, 0x40408080c0c0, 0x88888080, 0x40400000c0c0] [3, 3, 2, 2] 4 trace_40408888c0c0_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_8888c0c0_3⟩, ⟨⟨by decide, by decide, by decide, f_40408080c0c0_3⟩, ⟨⟨by decide, by decide, by decide, f_88888080_2⟩, ⟨⟨by decide, by decide, by decide, f_40400000c0c0_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44448080c0c0_4 : LowU true 0x44448080c0c0 target 4 :=
  prove_lowU true true 0x44448080c0c0 target 0x44480804040 [7, 15, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_44448888cccc_7_0 : List Nat := [0x1e200704204140d, 0x2010810502471e3, 0x44041000008880, 0x440414009403cf, 0x1432c82cf1c73c7, 0x4408c03cf3e5183, 0x4820f203120003, 0xe00013e5041800, 0x2071e000a321000, 0xc10610020820c7, 0x401c72071c60c5, 0x3cf3e500f3c1101, 0x88004f40f3cf940, 0x1041183143041, 0x1010481c72071e6, 0x1ce24702500f3c1, 0x2082c80c48800d1, 0x9600010412c82cf, 0x460c50cf40f3cf, 0x248208983800041, 0x1c0867840044041, 0xe500824f20724f, 0x1432d12cb0c48c0, 0x9e500b94b800183, 0x2102481d0247025, 0x208240d0000d1, 0x820902478801e3, 0x2810492220088c0, 0x1030cb0cb0cb441, 0x1433c60c50cb2c3, 0x183]
def trace_44448888cccc_7 : List Nat := trace_44448888cccc_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44448888cccc_7 : LowU true 0x44448888cccc target 7 :=
  prove_lowU_T true false 0x44448888cccc target 0x400000088c8c [6, 14, 23, 27, 31, 34, 38, 42] [0x40, 0x4000, 0x800000, 0x8000000, 0x80000000, 0x400000000, 0x4000000000, 0x40000000000] [0x44008888cc00, 0x4444008844cc, 0x44008800cc00, 0x44448800cc00, 0x44048808cc0c, 0x44408880ccc0, 0x44440000cccc, 0x444400004444, 0x44448080c4c4, 0x4444008800cc, 0x8888cccc, 0x44408880ccc, 0x444488884444, 0x444408084c4c, 0x40408888c0c0, 0x444488880000, 0x44448080c0c0] [6, 6, 5, 6, 6, 6, 5, 4, 6, 5, 4, 5, 5, 5, 5, 5, 4] 6 trace_44448888cccc_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44008888cc00_6⟩, ⟨⟨by decide, by decide, by decide, f_4444008844cc_6⟩, ⟨⟨by decide, by decide, by decide, f_44008800cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_44448800cc00_6⟩, ⟨⟨by decide, by decide, by decide, f_44048808cc0c_6⟩, ⟨⟨by decide, by decide, by decide, f_44408880ccc0_6⟩, ⟨⟨by decide, by decide, by decide, f_44440000cccc_5⟩, ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, ⟨⟨by decide, by decide, by decide, f_44448080c4c4_6⟩, ⟨⟨by decide, by decide, by decide, f_4444008800cc_5⟩, ⟨⟨by decide, by decide, by decide, f_8888cccc_4⟩, ⟨⟨by decide, by decide, by decide, f_44408880ccc_5⟩, ⟨⟨by decide, by decide, by decide, f_444488884444_5⟩, ⟨⟨by decide, by decide, by decide, f_444408084c4c_5⟩, ⟨⟨by decide, by decide, by decide, f_40408888c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_444488880000_5⟩, ⟨⟨by decide, by decide, by decide, f_44448080c0c0_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a050f0008040c0_6 : LowU true 0xa050f0008040c0 target 6 :=
  prove_lowU true true 0xa050f0008040c0 target 0xa000e000804040 [7, 36, 44, 46] [0x50f0000040c0] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_50f0000040c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fa5000000000_4 : LowU true 0xfa5000000000 target 4 :=
  prove_lowU true false 0xfa5000000000 target 0x521000000000 [38, 43, 45, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a00fa5000000000_5 : LowU true 0xa00fa5000000000 target 5 :=
  prove_lowU true true 0xa00fa5000000000 target 0xa00a84000000000 [36, 41, 44, 46] [0xfa5000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fa5000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fafa00000000_4 : LowU true 0xfafa00000000 target 4 :=
  prove_lowU true true 0xfafa00000000 target 0xa8e800000000 [33, 36, 41, 44, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_727200000000_3 : LowU true 0x727200000000 target 3 :=
  prove_lowU true false 0x727200000000 target 0x521200000000 [37, 38, 45] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_202323200000000_3 : LowU true 0x202323200000000 target 3 :=
  prove_lowU true false 0x202323200000000 target 0x2121200000000 [37, 45, 57] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_202222200000000_2 : LowU true 0x202222200000000 target 2 :=
  prove_lowU true false 0x202222200000000 target 0x2020200000000 [37, 45, 57] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_707000000000_2 : LowU true 0x707000000000 target 2 :=
  prove_lowU true false 0x707000000000 target 0x501000000000 [37, 38, 45] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
