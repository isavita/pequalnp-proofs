import RowSlice0081

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800aa00880088_4 : LowU true 0x8800aa00880088 target 4 :=
  prove_lowU true true 0x8800aa00880088 target 0x8800a800800000 [3, 7, 19, 33] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000f000c000c0_4 : LowU true 0xc000f000c000c0 target 4 :=
  prove_lowU true true 0xc000f000c000c0 target 0xc000e000c00040 [7, 36] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5a5a00004848_5 : LowU true 0x5a5a00004848 target 5 :=
  prove_lowU true false 0x5a5a00004848 target 0x521200000808 [6, 14, 35, 38, 43] [0x484800004848] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_484800004848_4⟩, True.intro⟩ (by decide +kernel)

def trace_c8c80000c8c8_4_0 : List Nat := [0x8008008008a4880, 0x824800880800824, 0x800924900920800, 0x920800022800820, 0x880020800922880, 0x800840800800800, 0x900840800800800, 0x900000000900800, 0x8008408c0840840]
def trace_c8c80000c8c8_4 : List Nat := trace_c8c80000c8c8_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c80000c8c8_4 : LowU true 0xc8c80000c8c8 target 4 :=
  prove_lowU_T true true 0xc8c80000c8c8 target 0x88c800004040 [3, 7, 11, 15, 46] [0x8, 0x80, 0x800, 0x8000, 0x400000000000] [] [] 3 trace_c8c80000c8c8_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)

def trace_c000f000c000c000_4_0 : List Nat := [0x820800861840000, 0x860800821800, 0x800800800820800, 0x8208008a2840020, 0x8408a0800822800, 0x821800820800861, 0x800000800860800, 0x800800840800800, 0x800880800000800, 0x800800800840880]
def trace_c000f000c000c000_4 : List Nat := trace_c000f000c000c000_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000f000c000c000_4 : LowU true 0xc000f000c000c000 target 4 :=
  prove_lowU_T true false 0xc000f000c000c000 target 0x4000500040008000 [14, 31, 45, 47, 63] [0x4000, 0x80000000, 0x200000000000, 0x800000000000, 0x8000000000000000] [] [] 3 trace_c000f000c000c000_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
