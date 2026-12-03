import RowSlice0103

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c400000000_2 : LowU true 0xc4c400000000 target 2 :=
  prove_lowU true true 0xc4c400000000 target 0x84c400000000 [46] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_202caca00000000_4 : LowU true 0x202caca00000000 target 4 :=
  prove_lowU true true 0x202caca00000000 target 0x20088c800000000 [33, 41, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2024e4e00000000_4 : LowU true 0x2024e4e00000000 target 4 :=
  prove_lowU true true 0x2024e4e00000000 target 0x2000c4c00000000 [33, 41, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_202cece00000000_5_0 : List Nat := [0xc30008000c30c4, 0x21002041800143, 0x22020020020000, 0x800060022023022, 0x22023022022001, 0x600040c30c0020, 0x800800000840081, 0x880880060001800, 0x18008c08808c0, 0x60001840060]
def trace_202cece00000000_5 : List Nat := trace_202cece00000000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_202cece00000000_5 : LowU true 0x202cece00000000 target 5 :=
  prove_lowU_T true true 0x202cece00000000 target 0x2008ccc00000000 [33, 41, 46, 49] [0x200000000, 0x20000000000, 0x400000000000, 0x2000000000000] [0xcccc00000000, 0xcece00000000, 0xc4c400000000, 0x202caca00000000, 0x2024e4e00000000] [2, 3, 2, 4, 4] 4 trace_202cece00000000_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc00000000_2⟩, ⟨⟨by decide, by decide, by decide, f_cece00000000_3⟩, ⟨⟨by decide, by decide, by decide, f_c4c400000000_2⟩, ⟨⟨by decide, by decide, by decide, f_202caca00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2024e4e00000000_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222222200000000_2 : LowU true 0x2222222200000000 target 2 :=
  prove_lowU true true 0x2222222200000000 target 0x2220202000000000 [33, 41, 49] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_22ccee00000000_4 : LowU true 0x22ccee00000000 target 4 :=
  prove_lowU true true 0x22ccee00000000 target 0x208cec00000000 [33, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222e2e200000000_4 : LowU true 0x2222e2e200000000 target 4 :=
  prove_lowU true true 0x2222e2e200000000 target 0x2220a0e000000000 [33, 41, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222cccc00000000_4 : LowU true 0x2222cccc00000000 target 4 :=
  prove_lowU true true 0x2222cccc00000000 target 0x22208ccc00000000 [46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222444400000000_4 : LowU true 0x2222444400000000 target 4 :=
  prove_lowU true true 0x2222444400000000 target 0x2220044400000000 [46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_22220e0e00000000_3 : LowU true 0x22220e0e00000000 target 3 :=
  prove_lowU true true 0x22220e0e00000000 target 0x22200c0c00000000 [33, 41, 49] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_2222eeee00000000_6_0 : List Nat := [0x8002cd0411413c8, 0x1c71ca00088000a, 0x472c71c1040001, 0x83089249281044, 0x10138b041880046, 0x4110124824a041, 0x8801820c21c91d0, 0x24934104404e8a2, 0x3401e3001044049, 0x4114120e208000, 0x24d0411011ca1c7, 0xd40f1820c2249, 0x200080000493a0, 0x220102cd880422, 0x89249362010320, 0x1820c21c1047082, 0x6083087247]
def trace_2222eeee00000000_6 : List Nat := trace_2222eeee00000000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222eeee00000000_6 : LowU true 0x2222eeee00000000 target 6 :=
  prove_lowU_T true true 0x2222eeee00000000 target 0x2220acec00000000 [33, 41, 46, 49] [0x200000000, 0x20000000000, 0x400000000000, 0x2000000000000] [0x2222ee0000000000, 0x2200ee0000000000, 0x2202ee0e00000000, 0x2200eecc00000000, 0x2200ee4400000000, 0x2220eee000000000, 0xeeee00000000, 0x2222666600000000, 0x202cece00000000, 0x2222222200000000, 0x2024e4e00000000, 0x22ccee00000000, 0x2222e2e200000000, 0x2222cccc00000000, 0x2222444400000000, 0x22220e0e00000000] [5, 4, 5, 5, 5, 5, 4, 5, 5, 2, 4, 4, 4, 4, 4, 3] 5 trace_2222eeee00000000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2222ee0000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2200ee0000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2202ee0e00000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2200eecc00000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2200ee4400000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2220eee000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_eeee00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2222666600000000_5⟩, ⟨⟨by decide, by decide, by decide, f_202cece00000000_5⟩, ⟨⟨by decide, by decide, by decide, f_2222222200000000_2⟩, ⟨⟨by decide, by decide, by decide, f_2024e4e00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_22ccee00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2222e2e200000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2222cccc00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_2222444400000000_4⟩, ⟨⟨by decide, by decide, by decide, f_22220e0e00000000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaaeeee00000000_6 : LowU true 0xaaaaeeee00000000 target 6 :=
  prove_lowU true true 0xaaaaeeee00000000 target 0xaaa8acec00000000 [33, 41, 46, 49] [0x2222eeee00000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2222eeee00000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00880088_4 : LowU true 0xaa00880088 target 4 :=
  prove_lowU true false 0xaa00880088 target 0x200080088 [23, 35, 37, 39] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaa88888888_5 : LowU true 0xaaaa88888888 target 5 :=
  prove_lowU true true 0xaaaa88888888 target 0xa8a888800000 [3, 7, 11, 15, 19, 33, 41] [0xaa00880088] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aa00880088_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
