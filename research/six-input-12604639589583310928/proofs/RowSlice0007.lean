import RowSlice0006

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c0040004c004000_4 : LowU true 0x4c0040004c004000 target 4 :=
  prove_lowU true false 0x4c0040004c004000 target 0x4000400044000000 [14, 27, 58, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000cc00c000_4 : LowU true 0xcc000000cc00c000 target 4 :=
  prove_lowU true true 0xcc000000cc00c000 target 0x8c00000088004000 [15, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc008000cc008000_4 : LowU true 0xcc008000cc008000 target 4 :=
  prove_lowU true true 0xcc008000cc008000 target 0x8c00800088000000 [15, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000000cc00c000_4 : LowU true 0xc000000cc00c000 target 4 :=
  prove_lowU true true 0xc000000cc00c000 target 0xc00000088004000 [15, 26, 30] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c00088008000_3 : LowU true 0xcc00c00088008000 target 3 :=
  prove_lowU true true 0xcc00c00088008000 target 0x8c00800088000000 [15, 46, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cc00c000cc00c000_6_0 : List Nat := [0xa040800040840, 0x8c0041041800220, 0x800840222004104, 0x8200081a0800281, 0x401e30010c7060, 0x47043840041181, 0x42044104000042, 0x2e0006186001840, 0x2410410411e2007, 0x1008238000432c1, 0x84000006200104a, 0x104041181047041, 0x41081281141284, 0x1441041010c7041, 0x4000108104204a, 0x181147307047041, 0x41081285104101, 0x824800001840042, 0x14b8e48808c78c0, 0x1041081]
def trace_cc00c000cc00c000_6 : List Nat := trace_cc00c000cc00c000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c000cc00c000_6 : LowU true 0xcc00c000cc00c000 target 6 :=
  prove_lowU_T true true 0xcc00c000cc00c000 target 0x8c00800088004000 [15, 26, 30, 46, 62] [0x8000, 0x4000000, 0x40000000, 0x400000000000, 0x4000000000000000] [0xc0000000c000, 0x4400c0004400c000, 0xcc00c000c000c000, 0x44004000cc00c000, 0xc00c0000c00c000, 0x4400400044004000, 0xcc00c000, 0x4c0040004c004000, 0xcc000000cc00c000, 0xcc008000cc008000, 0xc000000cc00c000, 0xcc00c00088008000] [3, 5, 5, 5, 5, 3, 3, 4, 4, 4, 4, 3] 5 trace_cc00c000cc00c000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_4400c0004400c000_5⟩, ⟨⟨by decide, by decide, by decide, f_cc00c000c000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_44004000cc00c000_5⟩, ⟨⟨by decide, by decide, by decide, f_c00c0000c00c000_5⟩, ⟨⟨by decide, by decide, by decide, f_4400400044004000_3⟩, ⟨⟨by decide, by decide, by decide, f_cc00c000_3⟩, ⟨⟨by decide, by decide, by decide, f_4c0040004c004000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cc00c000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc008000cc008000_4⟩, ⟨⟨by decide, by decide, by decide, f_c000000cc00c000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00c00088008000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccccc000ccccc000_7 : LowU true 0xccccc000ccccc000 target 7 :=
  prove_lowU true true 0xccccc000ccccc000 target 0x8ccc800088c04000 [15, 18, 19, 26, 30, 46, 62] [0xcc00c000cc00c000] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00c000cc00c000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0c000c0c0c000_5 : LowU true 0xc0c0c000c0c0c000 target 5 :=
  prove_lowU true true 0xc0c0c000c0c0c000 target 0x80c0800080c04000 [15, 30, 46, 62] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000c0c0c000_5 : LowU true 0xc000c0c0c000 target 5 :=
  prove_lowU true true 0xc000c0c0c000 target 0x800080c04000 [15, 30, 46] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c800c8c8c800_6 : LowU true 0xc800c8c8c800 target 6 :=
  prove_lowU true true 0xc800c8c8c800 target 0x880088c04000 [11, 15, 19, 30, 46] [0xc000c0c0c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c0c0c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8080800c8c8c800_6 : LowU true 0x8080800c8c8c800 target 6 :=
  prove_lowU true true 0x8080800c8c8c800 target 0x808080088c04000 [11, 15, 19, 30] [0xc0c0c000] [4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c80000c8c8c800_6 : LowU true 0xc80000c8c8c800 target 6 :=
  prove_lowU true true 0xc80000c8c8c800 target 0xc8000088c04000 [11, 15, 19, 30] [0xc8c8c800] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8c8c800_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8000000c800_3 : LowU true 0xc8000000c800 target 3 :=
  prove_lowU true false 0xc8000000c800 target 0x400000008800 [14, 43, 47] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_808c8000808c800_5 : LowU true 0x808c8000808c800 target 5 :=
  prove_lowU true true 0x808c8000808c800 target 0x808880008004000 [11, 15, 19, 46] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4040c8004040c800_5 : LowU true 0x4040c8004040c800 target 5 :=
  prove_lowU true false 0x4040c8004040c800 target 0x4000400040008800 [14, 22, 43, 47, 54] [0xc8000000c800] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8000000c800_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c80000c8c80000_4 : LowU true 0xc8c80000c8c80000 target 4 :=
  prove_lowU true true 0xc8c80000c8c80000 target 0x88c8000088c00000 [19, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c00000c0c000_4 : LowU true 0xc0c00000c0c000 target 4 :=
  prove_lowU true true 0xc0c00000c0c000 target 0xc0800000c04000 [15, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c80000c8c800_5 : LowU true 0xc8c80000c8c800 target 5 :=
  prove_lowU true true 0xc8c80000c8c800 target 0xc8880000c04000 [11, 15, 19, 46] [0xc0c00000c0c000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0c000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4848000048480000_4 : LowU true 0x4848000048480000 target 4 :=
  prove_lowU true true 0x4848000048480000 target 0x848000008400000 [19, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
