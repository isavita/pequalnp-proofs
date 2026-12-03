import RowSlice0064

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_484848484848_6_0 : List Nat := [0x1800041081880, 0xa00a0002842840, 0xa00a0002842840, 0xa00a0002902900, 0x20820023861001, 0x861023820020860, 0x21861021820023, 0x61061001063820, 0x62001061060001, 0x800082842840063, 0x82902900082802, 0x8e1840082802800, 0x2800083000040, 0xa00020c28000a1, 0x10c1041101041, 0x8000830c10e0020, 0x3840840800102, 0x23001101022820, 0x8400e00040840a4, 0x840000408a1800, 0x28000a1002880, 0x1010c10410840a4, 0x101800044840041, 0xc1880101000084, 0x121002102082082, 0x200200030a0002, 0xc3061001023820, 0x210040a1002]
def trace_484848484848_6 : List Nat := trace_484848484848_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_484848484848_6 : LowU true 0x484848484848 target 6 :=
  prove_lowU_T true true 0x484848484848 target 0x84808404040 [3, 11, 19, 30, 46] [0x8, 0x800, 0x80000, 0x40000000, 0x400000000000] [0x484800004848, 0x48484848, 0x404040404040, 0x80808080808] [4, 4, 2, 2] 5 trace_484848484848_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_484800004848_4⟩, ⟨⟨by decide, by decide, by decide, f_48484848_4⟩, ⟨⟨by decide, by decide, by decide, f_404040404040_2⟩, ⟨⟨by decide, by decide, by decide, f_80808080808_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4848484848484848_6 : LowU true 0x4848484848484848 target 6 :=
  prove_lowU true true 0x4848484848484848 target 0x848084808404040 [3, 11, 19, 30, 46, 62] [0x484848484848] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_484848484848_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7272000000000000_4 : LowU true 0x7272000000000000 target 4 :=
  prove_lowU true false 0x7272000000000000 target 0x5012000000000000 [53, 54, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7272720000000000_5 : LowU true 0x7272720000000000 target 5 :=
  prove_lowU true false 0x7272720000000000 target 0x5012520000000000 [45, 53, 54, 57, 61] [0x7272000000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_7272000000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fafa000000000000_4 : LowU true 0xfafa000000000000 target 4 :=
  prove_lowU true true 0xfafa000000000000 target 0xaae8000000000000 [49, 52, 60, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_32fa320000000000_4 : LowU true 0x32fa320000000000 target 4 :=
  prove_lowU true true 0x32fa320000000000 target 0x22e8200000000000 [41, 44, 49, 52, 60] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3232fa0000000000_4 : LowU true 0x3232fa0000000000 target 4 :=
  prove_lowU true false 0x3232fa0000000000 target 0x1012520000000000 [43, 45, 47, 53, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0afa0000000000_4 : LowU true 0xa0afa0000000000 target 4 :=
  prove_lowU true true 0xa0afa0000000000 target 0xa08a80000000000 [41, 44, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_afa0a0000000000_4 : LowU true 0xafa0a0000000000 target 4 :=
  prove_lowU true true 0xafa0a0000000000 target 0xae8080000000000 [41, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fa00fa0000000000_3 : LowU true 0xfa00fa0000000000 target 3 :=
  prove_lowU true true 0xfa00fa0000000000 target 0xaa00a80000000000 [41, 44, 46, 60, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5050fa0000000000_4 : LowU true 0x5050fa0000000000 target 4 :=
  prove_lowU true false 0x5050fa0000000000 target 0x5010520000000000 [43, 45, 47, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8fac80000000000_4 : LowU true 0xc8fac80000000000 target 4 :=
  prove_lowU true true 0xc8fac80000000000 target 0x88e8880000000000 [46, 49, 52, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cacaca0000000000_4 : LowU true 0xcacaca0000000000 target 4 :=
  prove_lowU true true 0xcacaca0000000000 target 0x8ac8880000000000 [41, 46, 49, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5a5a5a0000000000_4 : LowU true 0x5a5a5a0000000000 target 4 :=
  prove_lowU true false 0x5a5a5a0000000000 target 0x5012520000000000 [43, 51, 54, 57, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fafa0000000000_4 : LowU true 0xfafa0000000000 target 4 :=
  prove_lowU true true 0xfafa0000000000 target 0xe8a80000000000 [41, 44, 46, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
