import RowSlice0223

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c4808000c40080_5 : LowU true 0xc4c4808000c40080 target 5 :=
  prove_lowU true true 0xc4c4808000c40080 target 0x84c4808000c00000 [7, 18, 62] [0x4444000000440000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000000440000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8080c4c4008000c4_5 : LowU true 0x8080c4c4008000c4 target 5 :=
  prove_lowU true true 0x8080c4c4008000c4 target 0x808084c400800040 [2, 7, 46] [0x444400000044] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400000044_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c4000000c40000_4 : LowU true 0xc4c4000000c40000 target 4 :=
  prove_lowU true true 0xc4c4000000c40000 target 0x84c4000000c00000 [18, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c4000000c4_4 : LowU true 0xc4c4000000c4 target 4 :=
  prove_lowU true true 0xc4c4000000c4 target 0x84c400000040 [2, 7, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0c0c000c000c0_4 : LowU true 0xc0c0c0c000c000c0 target 4 :=
  prove_lowU true true 0xc0c0c0c000c000c0 target 0x80c080c000c00040 [7, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c400c40000c400c4_5 : LowU true 0xc400c40000c400c4 target 5 :=
  prove_lowU true true 0xc400c40000c400c4 target 0x8400840000c00040 [2, 7, 18, 46, 62] [0xc000c00000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c00000c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444444400440044_3 : LowU true 0x4444444400440044 target 3 :=
  prove_lowU true true 0x4444444400440044 target 0x444044400400040 [2, 18, 46, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c480c48000800080_3 : LowU true 0xc480c48000800080 target 3 :=
  prove_lowU true true 0xc480c48000800080 target 0x8480848000800000 [7, 46, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_c4c4c4c400c400c4_6_0 : List Nat := [0x1498001460c4103, 0x218e1005163800, 0x2610088e0008260, 0x410420440c40e1, 0x8c0147800141042, 0x2061808e3005163, 0x14a800141042046, 0x8128a800280007, 0x2078401c5145041, 0x8000078402238c0, 0x7163005041081, 0x8008000058802a2, 0x8c00410818008c0, 0x58008c0800]
def trace_c4c4c4c400c400c4_6 : List Nat := trace_c4c4c4c400c400c4_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c4c4c400c400c4_6 : LowU true 0xc4c4c4c400c400c4 target 6 :=
  prove_lowU_T true true 0xc4c4c4c400c400c4 target 0x84c484c400c00040 [2, 7, 18, 46, 62] [0x4, 0x80, 0x40000, 0x400000000000, 0x4000000000000000] [0xc4c4808000c40080, 0x8080c4c4008000c4, 0xc4c4000000c40000, 0xc4c4000000c4, 0xc0c0c0c000c000c0, 0xc400c40000c400c4, 0xc400c400c400c4, 0x4444444400440044, 0xc400c4, 0xc480c48000800080] [5, 5, 4, 4, 4, 5, 3, 3, 2, 3] 5 trace_c4c4c4c400c400c4_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c4c4808000c40080_5⟩, ⟨⟨by decide, by decide, by decide, f_8080c4c4008000c4_5⟩, ⟨⟨by decide, by decide, by decide, f_c4c4000000c40000_4⟩, ⟨⟨by decide, by decide, by decide, f_c4c4000000c4_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c000c000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_c400c40000c400c4_5⟩, ⟨⟨by decide, by decide, by decide, f_c400c400c400c4_3⟩, ⟨⟨by decide, by decide, by decide, f_4444444400440044_3⟩, ⟨⟨by decide, by decide, by decide, f_c400c4_2⟩, ⟨⟨by decide, by decide, by decide, f_c480c48000800080_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8080c0c0008000c0_4 : LowU true 0x8080c0c0008000c0 target 4 :=
  prove_lowU true true 0x8080c0c0008000c0 target 0x808080c000800040 [7, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc0000000c0_4 : LowU true 0xccc0000000c0 target 4 :=
  prove_lowU true true 0xccc0000000c0 target 0x8cc000000040 [7, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8880ccc0008000c0_5 : LowU true 0x8880ccc0008000c0 target 5 :=
  prove_lowU true true 0x8880ccc0008000c0 target 0x88808cc000800040 [7, 46] [0xccc0000000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ccc0000000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0000000cc_4 : LowU true 0xc0c0000000cc target 4 :=
  prove_lowU true false 0xc0c0000000cc target 0x40000000008c [6, 38, 39, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8080c0c0008800cc_5 : LowU true 0x8080c0c0008800cc target 5 :=
  prove_lowU true true 0x8080c0c0008800cc target 0x808080c000800040 [2, 3, 7, 19, 46] [0xc0c0000000cc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0000000cc_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00000000cc_4 : LowU true 0xcc00000000cc target 4 :=
  prove_lowU true false 0xcc00000000cc target 0x40000000008c [6, 42, 43, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800cc00008800cc_5 : LowU true 0x8800cc00008800cc target 5 :=
  prove_lowU true true 0x8800cc00008800cc target 0x88008c0000800040 [2, 3, 7, 19, 46] [0xcc00000000cc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00000000cc_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800cc008800cc_3 : LowU true 0x8800cc008800cc target 3 :=
  prove_lowU true true 0x8800cc008800cc target 0x8800cc00800040 [2, 3, 7, 19] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800cc_2 : LowU true 0x8800cc target 2 :=
  prove_lowU true false 0x8800cc target 0x8008c [6, 23] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800cc4400000044_4 : LowU true 0x8800cc4400000044 target 4 :=
  prove_lowU true true 0x8800cc4400000044 target 0x88008c4400000040 [2, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888444400880044_4 : LowU true 0x8888444400880044 target 4 :=
  prove_lowU true true 0x8888444400880044 target 0x8888044400800040 [2, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
