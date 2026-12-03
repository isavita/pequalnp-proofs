import RowSlice0020

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0ccc0c0_5 : LowU true 0xc0ccc0c0 target 5 :=
  prove_lowU true false 0xc0ccc0c0 target 0x400c8080 [6, 14, 22, 23, 31] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccccc000_5 : LowU true 0xccccc000 target 5 :=
  prove_lowU true false 0xccccc000 target 0x440c8000 [14, 22, 23, 27, 31] [0xc0ccc000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0ccc000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c4c0c0_5 : LowU true 0xc4c4c0c0 target 5 :=
  prove_lowU true false 0xc4c4c0c0 target 0x44048080 [6, 14, 22, 23, 31] [0xc0c0c0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c8c0c0_5 : LowU true 0xc8c8c0c0 target 5 :=
  prove_lowU true true 0xc8c8c0c0 target 0x88c04040 [7, 15, 19, 30] [0xc0c0c0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c040c040_4 : LowU true 0xc040c040 target 4 :=
  prove_lowU true true 0xc040c040 target 0x80404040 [15, 30] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc44c040_5 : LowU true 0xcc44c040 target 5 :=
  prove_lowU true true 0xcc44c040 target 0x88404040 [15, 18, 26, 30] [0xc040c040] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c040c040_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c000c0_3 : LowU true 0xc0c000c0 target 3 :=
  prove_lowU true true 0xc0c000c0 target 0x80c00040 [7, 30] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc00c0_4 : LowU true 0xccc00c0 target 4 :=
  prove_lowU true false 0xccc00c0 target 0x40c0080 [6, 22, 23, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c0_2 : LowU true 0xcc00c0 target 2 :=
  prove_lowU true false 0xcc00c0 target 0xc0080 [6, 22, 23] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cccc00c0_5_0 : List Nat := [0xa0004081001800, 0xc2840800000800, 0x21200048c0083, 0x10818008800a1, 0x230020c3080060, 0x20023020020020, 0xa20028000a2020, 0x60001062002800, 0x238e20020c30a2, 0x1200218e1021120, 0xa20028428400a3, 0x22]
def trace_cccc00c0_5 : List Nat := trace_cccc00c0_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc00c0_5 : LowU true 0xcccc00c0 target 5 :=
  prove_lowU_T true false 0xcccc00c0 target 0x440c0080 [6, 22, 23, 27, 31] [0x40, 0x400000, 0x800000, 0x8000000, 0x80000000] [0xcccc0000, 0xc0c000c0, 0xccc00c0, 0xcc00c0] [3, 3, 4, 2] 4 trace_cccc00c0_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_ccc00c0_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00c0_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c080c080_3 : LowU true 0xc080c080 target 3 :=
  prove_lowU true false 0xc080c080 target 0x40008080 [14, 23, 31] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_88888080_2 : LowU true 0x88888080 target 2 :=
  prove_lowU true false 0x88888080 target 0x88080 [23, 27, 31] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc880000_2 : LowU true 0xcc880000 target 2 :=
  prove_lowU true false 0xcc880000 target 0x44080000 [23, 27, 31] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cc88c080_5_0 : List Nat := [0x800100002021002, 0x4042840060004, 0xa1001880044120, 0x101020002084840, 0x28400a0004800, 0x23020021020021, 0x8208000c4840060, 0x10e0800804800, 0xa00010810a1, 0x63020020021, 0x428800610010c1, 0x430e0003001880, 0xc1840041041840]
def trace_cc88c080_5 : List Nat := trace_cc88c080_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc88c080_5 : LowU true 0xcc88c080 target 5 :=
  prove_lowU_T true false 0xcc88c080 target 0x44088080 [14, 23, 27, 31] [0x4000, 0x800000, 0x8000000, 0x80000000] [0xc080c080, 0xcc00c000, 0x88888080, 0xcc880000] [3, 3, 2, 2] 4 trace_cc88c080_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c080c080_3⟩, ⟨⟨by decide, by decide, by decide, f_cc00c000_3⟩, ⟨⟨by decide, by decide, by decide, f_88888080_2⟩, ⟨⟨by decide, by decide, by decide, f_cc880000_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c4040_4 : LowU true 0x4c4c4040 target 4 :=
  prove_lowU true false 0x4c4c4040 target 0x440c0000 [6, 14, 22, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc8080_4 : LowU true 0xcccc8080 target 4 :=
  prove_lowU true false 0xcccc8080 target 0x440c8080 [22, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc0c0_4 : LowU true 0xc0cc0c0 target 4 :=
  prove_lowU true false 0xc0cc0c0 target 0x40c8080 [6, 14, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0cc000_4 : LowU true 0xcc0cc000 target 4 :=
  prove_lowU true false 0xcc0cc000 target 0x440c8000 [14, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444c0c0_3 : LowU true 0x4444c0c0 target 3 :=
  prove_lowU true false 0x4444c0c0 target 0x44048080 [6, 14, 22] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
