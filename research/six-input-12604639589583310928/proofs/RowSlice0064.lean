import RowSlice0063

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_fa000000c800_5_0 : List Nat := [0x800100002021002, 0x4042840060004, 0xa1001880044120, 0x101020002084840, 0x28400a0004800, 0x23020021020021, 0x8208000c4840060, 0x10e0800804800, 0xa00010810a1, 0x63020020021, 0x428800610010c1, 0x430e0003001880, 0xc1840041041840]
def trace_fa000000c800_5 : List Nat := trace_fa000000c800_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fa000000c800_5 : LowU true 0xfa000000c800 target 5 :=
  prove_lowU_T true false 0xfa000000c800 target 0x520000008800 [14, 43, 45, 47] [0x4000, 0x80000000000, 0x200000000000, 0x800000000000] [0xc8000000c800, 0xf0000000c000, 0xaa0000008800, 0xfa0000000000] [3, 3, 2, 2] 4 trace_fa000000c800_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8000000c800_3⟩, ⟨⟨by decide, by decide, by decide, f_f0000000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_aa0000008800_2⟩, ⟨⟨by decide, by decide, by decide, f_fa0000000000_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fa000000c8_4 : LowU true 0xfa000000c8 target 4 :=
  prove_lowU true true 0xfa000000c8 target 0xe800000040 [3, 7, 33, 36] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00aa00880088_4 : LowU true 0xaa00aa00880088 target 4 :=
  prove_lowU true true 0xaa00aa00880088 target 0xa800a800800000 [3, 7, 19, 33, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000f000c000c0_4 : LowU true 0xf000f000c000c0 target 4 :=
  prove_lowU true true 0xf000f000c000c0 target 0xe000e000c00040 [7, 36, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_32003200c800c8_5 : LowU true 0x32003200c800c8 target 5 :=
  prove_lowU true false 0x32003200c800c8 target 0x12001200080088 [6, 22, 23, 37, 53] [0x30003000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30003000c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a000a00c800c8_4 : LowU true 0xa000a00c800c8 target 4 :=
  prove_lowU true false 0xa000a00c800c8 target 0x2000200080088 [6, 22, 23, 35, 51] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c800c800c800c8_3 : LowU true 0xc800c800c800c8 target 3 :=
  prove_lowU true true 0xc800c800c800c8 target 0xc800c800c00040 [3, 7, 19] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c800c8_2 : LowU true 0xc800c8 target 2 :=
  prove_lowU true false 0xc800c8 target 0x80088 [6, 22, 23] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fa00fa00c800c8_6 : LowU true 0xfa00fa00c800c8 target 6 :=
  prove_lowU true true 0xfa00fa00c800c8 target 0xe800e800c00040 [3, 7, 19, 33, 36, 49, 52] [0xfa000000c80000, 0xfa000000c8, 0xaa00aa00880088, 0xf000f000c000c0, 0x32003200c800c8, 0xa000a00c800c8, 0xc800c800c800c8, 0xc800c8] [4, 4, 4, 4, 5, 4, 3, 2] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fa000000c80000_4⟩, ⟨⟨by decide, by decide, by decide, f_fa000000c8_4⟩, ⟨⟨by decide, by decide, by decide, f_aa00aa00880088_4⟩, ⟨⟨by decide, by decide, by decide, f_f000f000c000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_32003200c800c8_5⟩, ⟨⟨by decide, by decide, by decide, f_a000a00c800c8_4⟩, ⟨⟨by decide, by decide, by decide, f_c800c800c800c8_3⟩, ⟨⟨by decide, by decide, by decide, f_c800c8_2⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_484800004848_4 : LowU true 0x484800004848 target 4 :=
  prove_lowU true true 0x484800004848 target 0x84800004040 [3, 11, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_48484848_4 : LowU true 0x48484848 target 4 :=
  prove_lowU true false 0x48484848 target 0x40080808 [6, 14, 22, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404040404040_2 : LowU true 0x404040404040 target 2 :=
  prove_lowU true true 0x404040404040 target 0x4000404040 [30, 46] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80808080808_2 : LowU true 0x80808080808 target 2 :=
  prove_lowU true false 0x80808080808 target 0x80808 [27, 35, 43] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
