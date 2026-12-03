import RowSlice0215

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33300000ccc0000_4 : LowU true 0x33300000ccc0000 target 4 :=
  prove_lowU true false 0x33300000ccc0000 target 0x1130000040c0000 [22, 23, 27, 53, 57] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_222022208880888_4 : LowU true 0x222022208880888 target 4 :=
  prove_lowU true false 0x222022208880888 target 0x2020200080888 [23, 27, 37, 53, 57] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc0ccc_4 : LowU true 0xccc0ccc target 4 :=
  prove_lowU true false 0xccc0ccc target 0x40c0c8c [6, 22, 23, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_33300000ccc_4_0 : List Nat := [0x800820800021840, 0x861840020800821, 0x800821800820800, 0x820800840840860, 0x840860800800800, 0x800000800800800, 0x800800840000800, 0x800800840800800, 0x800000800000800]
def trace_33300000ccc_4 : List Nat := trace_33300000ccc_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33300000ccc_4 : LowU true 0x33300000ccc target 4 :=
  prove_lowU_T true false 0x33300000ccc target 0x31300000c8c [6, 37] [0x40, 0x2000000000] [] [] 3 trace_33300000ccc_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_333033300000000_3 : LowU true 0x333033300000000 target 3 :=
  prove_lowU true false 0x333033300000000 target 0x113031300000000 [37, 53, 57] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_33303330ccc0ccc_7_0 : List Nat := [0x1051200020a6840, 0x82120005166800, 0x120001041064900, 0x10410668c0041, 0x30e4880041123, 0xc0824800120120, 0x10468801a2006, 0x8400c48c00411a2, 0x8c00418c0800041, 0x438000e5024003, 0x8000660010c1800, 0x410410a10030c4, 0x410a3001045800, 0xa10010458c0041, 0x1668c0005800083, 0x41800144880145, 0x620010c1800043, 0x800000043045045, 0x924900904800824, 0x420c1043804800, 0x450630010c1041, 0x20028c0142045, 0x420829a4002122, 0x8c00410810a3001, 0x10c1060005042, 0xc18c0043043060, 0x600030c5800081, 0x8000410c1880041, 0x410c18c0041801, 0x8c08268000018c0, 0x804800926900904, 0x8808858808c28c0, 0xc10438c58c0882, 0x1041]
def trace_33303330ccc0ccc_7 : List Nat := trace_33303330ccc0ccc_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33303330ccc0ccc_7 : LowU true 0x33303330ccc0ccc target 7 :=
  prove_lowU_T true false 0x33303330ccc0ccc target 0x1130313040c0c8c [6, 22, 23, 27, 37, 53, 57] [0x40, 0x400000, 0x800000, 0x8000000, 0x2000000000, 0x20000000000000, 0x200000000000000] [0x30003000c000c0, 0x33300000ccc0000, 0x222022208880888, 0xccc0ccc, 0x33300000ccc, 0x333033300000000] [4, 4, 4, 4, 4, 3] 6 trace_33303330ccc0ccc_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30003000c000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_33300000ccc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_222022208880888_4⟩, ⟨⟨by decide, by decide, by decide, f_ccc0ccc_4⟩, ⟨⟨by decide, by decide, by decide, f_33300000ccc_4⟩, ⟨⟨by decide, by decide, by decide, f_333033300000000_3⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaa00000ccc0000_4 : LowU true 0xaaa00000ccc0000 target 4 :=
  prove_lowU true true 0xaaa00000ccc0000 target 0xaa8000008c00000 [18, 19, 26, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0a0a0a0c0c0c0c_4 : LowU true 0xa0a0a0a0c0c0c0c target 4 :=
  prove_lowU true false 0xa0a0a0a0c0c0c0c target 0x20202040c0c0c [27, 35, 43, 51, 57, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_222022200000000_2 : LowU true 0x222022200000000 target 2 :=
  prove_lowU true false 0x222022200000000 target 0x2020200000000 [37, 53, 57] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaa00000ccc_4 : LowU true 0xaaa00000ccc target 4 :=
  prove_lowU true false 0xaaa00000ccc target 0x20200000c8c [6, 35, 37, 39, 43] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a000a000c000c0_2 : LowU true 0xa000a000c000c0 target 2 :=
  prove_lowU true true 0xa000a000c000c0 target 0xa000a000c00040 [7] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
