import RowSlice0210

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3232000000000000_2 : LowU true 0x3232000000000000 target 2 :=
  prove_lowU true false 0x3232000000000000 target 0x1012000000000000 [53, 57, 61] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2020a0a00000000_2 : LowU true 0x2020a0a00000000 target 2 :=
  prove_lowU true false 0x2020a0a00000000 target 0x2020200000000 [35, 43, 57] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3232505000000000_4 : LowU true 0x3232505000000000 target 4 :=
  prove_lowU true false 0x3232505000000000 target 0x1012501000000000 [38, 53, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_32c8fa00000000_4 : LowU true 0x32c8fa00000000 target 4 :=
  prove_lowU true true 0x32c8fa00000000 target 0x2088e800000000 [33, 36, 46, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_12125a5a00000000_4 : LowU true 0x12125a5a00000000 target 4 :=
  prove_lowU true false 0x12125a5a00000000 target 0x1012521200000000 [35, 38, 43, 57] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3232c8c800000000_4 : LowU true 0x3232c8c800000000 target 4 :=
  prove_lowU true true 0x3232c8c800000000 target 0x222088c800000000 [46, 49, 52, 60] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_3232fafa00000000_6_0 : List Nat := [0x2ca1601e000c0ce, 0xcb1ca189021006, 0x202182202202202, 0x101041041800042, 0x2ca8648401a19c0, 0x3030c3002800083, 0x8c0122004880202, 0x41041044062008, 0x282182182282344, 0x344041041044042]
def trace_3232fafa00000000_6 : List Nat := trace_3232fafa00000000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3232fafa00000000_6 : LowU true 0x3232fafa00000000 target 6 :=
  prove_lowU_T true true 0x3232fafa00000000 target 0x2220a8e800000000 [33, 36, 41, 44, 46, 49, 52, 60] [0x200000000, 0x1000000000, 0x20000000000, 0x100000000000, 0x400000000000, 0x2000000000000, 0x10000000000000, 0x1000000000000000] [0x3210fa5000000000, 0xfafa00000000, 0x3232fa0000000000, 0x2320afa00000000, 0x3200fac800000000, 0x32320a0a00000000, 0x3232323200000000, 0x3232000000000000, 0x2020a0a00000000, 0x3232505000000000, 0x202caca00000000, 0x32c8fa00000000, 0x12125a5a00000000, 0x3232c8c800000000] [5, 4, 4, 4, 4, 4, 3, 2, 2, 4, 4, 4, 4, 4] 5 trace_3232fafa00000000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3210fa5000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_fafa00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_3232fa0000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2320afa00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_3200fac800000000_4⟩, ⟨⟨by decide, by decide, by decide, f_32320a0a00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_3232323200000000_3⟩, ⟨⟨by decide, by decide, by decide, f_3232000000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_2020a0a00000000_2⟩, ⟨⟨by decide, by decide, by decide, f_3232505000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_202caca00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_32c8fa00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_12125a5a00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_3232c8c800000000_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_770000000000_3 : LowU true 0x770000000000 target 3 :=
  prove_lowU true false 0x770000000000 target 0x530000000000 [42, 45] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222770000000000_5 : LowU true 0x2222770000000000 target 5 :=
  prove_lowU true false 0x2222770000000000 target 0x2530000000000 [42, 45, 53, 57, 61] [0x770000000000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_770000000000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2200770000000000_4 : LowU true 0x2200770000000000 target 4 :=
  prove_lowU true false 0x2200770000000000 target 0x530000000000 [42, 45, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2202770700000000_5 : LowU true 0x2202770700000000 target 5 :=
  prove_lowU true false 0x2202770700000000 target 0x2530300000000 [34, 42, 45, 57, 61] [0x2200770000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2200770000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2200775500000000_5 : LowU true 0x2200775500000000 target 5 :=
  prove_lowU true false 0x2200775500000000 target 0x531100000000 [34, 38, 42, 45, 57, 61] [0x2200770000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2200770000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_774400000000_4 : LowU true 0x774400000000 target 4 :=
  prove_lowU true false 0x774400000000 target 0x530000000000 [34, 38, 42, 45] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2200774400000000_5 : LowU true 0x2200774400000000 target 5 :=
  prove_lowU true true 0x2200774400000000 target 0x2200244400000000 [40, 41, 44, 46] [0x774400000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_774400000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2220777000000000_5 : LowU true 0x2220777000000000 target 5 :=
  prove_lowU true true 0x2220777000000000 target 0x2220246000000000 [36, 40, 41, 44, 46] [0x2200770000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2200770000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_777700000000_4 : LowU true 0x777700000000 target 4 :=
  prove_lowU true false 0x777700000000 target 0x531300000000 [34, 37, 38, 42, 45] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222727200000000_5 : LowU true 0x2222727200000000 target 5 :=
  prove_lowU true false 0x2222727200000000 target 0x2521200000000 [37, 38, 45, 53, 57, 61] [0x202727200000000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_202727200000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222707000000000_4 : LowU true 0x2222707000000000 target 4 :=
  prove_lowU true true 0x2222707000000000 target 0x2220206000000000 [36, 44, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_202474700000000_4 : LowU true 0x202474700000000 target 4 :=
  prove_lowU true false 0x202474700000000 target 0x2430300000000 [34, 38, 42, 57] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222555500000000_4 : LowU true 0x2222555500000000 target 4 :=
  prove_lowU true false 0x2222555500000000 target 0x2511100000000 [34, 38, 42, 53, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
