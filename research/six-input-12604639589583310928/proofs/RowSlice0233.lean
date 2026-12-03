import RowSlice0232

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_880088888800_3 : LowU true 0x880088888800 target 3 :=
  prove_lowU true true 0x880088888800 target 0x880088800000 [11, 15, 19] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0088008800_3 : LowU true 0xcc0088008800 target 3 :=
  prove_lowU true true 0xcc0088008800 target 0x8c0088000000 [11, 15, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0000008800_2 : LowU true 0xcc0000008800 target 2 :=
  prove_lowU true false 0xcc0000008800 target 0x400000008800 [42, 43, 47] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cc0088888800_5_0 : List Nat := [0x840084082000840, 0x3800800800800, 0x230018808400e0, 0x8800a2002063, 0x418400e0003880, 0x41120004840042, 0x8808808808c0042, 0x800800840840000, 0x63023001800800, 0x8400008400e0003, 0x43041120004840, 0x840800840800800, 0x23001800120004, 0x63]
def trace_cc0088888800_5 : List Nat := trace_cc0088888800_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0088888800_5 : LowU true 0xcc0088888800 target 5 :=
  prove_lowU_T true true 0xcc0088888800 target 0x8c0088800000 [11, 15, 19, 46] [0x800, 0x8000, 0x80000, 0x400000000000] [0x880088888800, 0xcc0088008800, 0xcc0000008800, 0x88888800] [3, 3, 2, 2] 4 trace_cc0088888800_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_880088888800_3⟩, ⟨⟨by decide, by decide, by decide, f_cc0088008800_3⟩, ⟨⟨by decide, by decide, by decide, f_cc0000008800_2⟩, ⟨⟨by decide, by decide, by decide, f_88888800_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_808088888080_3 : LowU true 0x808088888080 target 3 :=
  prove_lowU true true 0x808088888080 target 0x808088800000 [7, 15, 19] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c080808080_3 : LowU true 0xc0c080808080 target 3 :=
  prove_lowU true true 0xc0c080808080 target 0x80c080800000 [7, 15, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c000008080_2 : LowU true 0xc0c000008080 target 2 :=
  prove_lowU true false 0xc0c000008080 target 0x400000008080 [38, 39, 47] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_c0c088888080_5_0 : List Nat := [0x840084082000840, 0x3800800800800, 0x230018808400e0, 0x8800a2002063, 0x418400e0003880, 0x41120004840042, 0x8808808808c0042, 0x800800840840000, 0x63023001800800, 0x8400008400e0003, 0x43041120004840, 0x840800840800800, 0x23001800120004, 0x63]
def trace_c0c088888080_5 : List Nat := trace_c0c088888080_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c088888080_5 : LowU true 0xc0c088888080 target 5 :=
  prove_lowU_T true true 0xc0c088888080 target 0x80c088800000 [7, 15, 19, 46] [0x80, 0x8000, 0x80000, 0x400000000000] [0x808088888080, 0xc0c080808080, 0xc0c000008080, 0x88888080] [3, 3, 2, 2] 4 trace_c0c088888080_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_808088888080_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c080808080_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c000008080_2⟩, ⟨⟨by decide, by decide, by decide, f_88888080_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc00000088_3 : LowU true 0xcccc00000088 target 3 :=
  prove_lowU true true 0xcccc00000088 target 0x8ccc00000000 [3, 7, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc4400000000_2 : LowU true 0xcc4400000000 target 2 :=
  prove_lowU true true 0xcc4400000000 target 0x8c4400000000 [46] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44cc00880088_4 : LowU true 0x44cc00880088 target 4 :=
  prove_lowU true true 0x44cc00880088 target 0x4cc00800000 [3, 7, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc8800880088_4 : LowU true 0xcc8800880088 target 4 :=
  prove_lowU true true 0xcc8800880088 target 0x8c8800800000 [3, 7, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cccc00880088_5_0 : List Nat := [0x60001081000880, 0x21020020001800, 0x50c30e0020000, 0x800062023023022, 0x800060000021001, 0x8c0081800060001, 0x1030c38808c0880, 0x800000840800800, 0x8c0800800060001, 0x1030c38808c0880, 0x8808c08c0880]
def trace_cccc00880088_5 : List Nat := trace_cccc00880088_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc00880088_5 : LowU true 0xcccc00880088 target 5 :=
  prove_lowU_T true true 0xcccc00880088 target 0x8ccc00800000 [3, 7, 19, 46] [0x8, 0x80, 0x80000, 0x400000000000] [0xcccc00000000, 0xcccc00000088, 0xcc4400000000, 0x44cc00880088, 0xcc8800880088] [2, 3, 2, 4, 4] 4 trace_cccc00880088_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc00000000_2⟩, ⟨⟨by decide, by decide, by decide, f_cccc00000088_3⟩, ⟨⟨by decide, by decide, by decide, f_cc4400000000_2⟩, ⟨⟨by decide, by decide, by decide, f_44cc00880088_4⟩, ⟨⟨by decide, by decide, by decide, f_cc8800880088_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc00000808_3 : LowU true 0xcccc00000808 target 3 :=
  prove_lowU true true 0xcccc00000808 target 0x8ccc00000000 [3, 11, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c808080808_4 : LowU true 0xc8c808080808 target 4 :=
  prove_lowU true true 0xc8c808080808 target 0x88c808000000 [3, 11, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
