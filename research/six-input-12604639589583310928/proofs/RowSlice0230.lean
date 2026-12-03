import RowSlice0229

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccccccc00880088_5 : LowU true 0xcccccccc00880088 target 5 :=
  prove_lowU true true 0xcccccccc00880088 target 0x8ccc8ccc00800000 [3, 7, 19, 46, 62] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2200220000880088_4 : LowU true 0x2200220000880088 target 4 :=
  prove_lowU true false 0x2200220000880088 target 0x20000080088 [23, 45, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00aa0000000000_2 : LowU true 0xaa00aa0000000000 target 2 :=
  prove_lowU true true 0xaa00aa0000000000 target 0xaa00a80000000000 [41] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800880000880088_2 : LowU true 0x8800880000880088 target 2 :=
  prove_lowU true true 0x8800880000880088 target 0x8800880000800000 [3, 7, 19] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_aa00aa0000880088_5_0 : List Nat := [0x800821800882880, 0x8428408a1800802, 0x800802800822800, 0x8e30218a1001862, 0x218e00238a0023, 0xe30038c0840021, 0x230238e30038c0, 0x8c08800c1800041, 0x38e1023000880, 0xe3023003880022, 0x230238e30038c0, 0x23021001800041, 0x38e20230e1000]
def trace_aa00aa0000880088_5 : List Nat := trace_aa00aa0000880088_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00aa0000880088_5 : LowU true 0xaa00aa0000880088 target 5 :=
  prove_lowU_T true true 0xaa00aa0000880088 target 0xaa00a80000800000 [3, 7, 19, 41] [0x8, 0x80, 0x80000, 0x20000000000] [0x2200220000880088, 0xaa00aa0000000000, 0x8800880000880088] [4, 2, 2] 4 trace_aa00aa0000880088_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2200220000880088_4⟩, ⟨⟨by decide, by decide, by decide, f_aa00aa0000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_8800880000880088_2⟩, True.intro⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa88aa8800880088_5 : LowU true 0xaa88aa8800880088 target 5 :=
  prove_lowU true true 0xaa88aa8800880088 target 0xaa88a88800800000 [3, 7, 19, 41] [0xaa00aa0000880088] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aa00aa0000880088_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55cc000000880000_4 : LowU true 0x55cc000000880000 target 4 :=
  prove_lowU true true 0x55cc000000880000 target 0x4cc000000800000 [19, 56, 60, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55cc55cc00880088_5 : LowU true 0x55cc55cc00880088 target 5 :=
  prove_lowU true true 0x55cc55cc00880088 target 0x4cc04cc00800000 [3, 7, 19, 40, 44, 46, 56, 60, 62] [0x55cc000000880000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_55cc000000880000_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
