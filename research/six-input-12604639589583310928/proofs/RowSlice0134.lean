import RowSlice0133

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_30300030c0c000c0_5 : LowU true 0x30300030c0c000c0 target 5 :=
  prove_lowU true true 0x30300030c0c000c0 target 0x2020002080c00040 [7, 30, 36, 52, 60] [0x30003000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30003000c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc00cc_5 : LowU true 0xcccc00cc target 5 :=
  prove_lowU true false 0xcccc00cc target 0x440c008c [6, 22, 23, 27, 31] [0xcccc00c0] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc00c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33330000cccc0000_4 : LowU true 0x33330000cccc0000 target 4 :=
  prove_lowU true false 0x33330000cccc0000 target 0x11130000440c0000 [22, 23, 27, 31, 53, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222002288880088_3 : LowU true 0x2222002288880088 target 3 :=
  prove_lowU true true 0x2222002288880088 target 0x2220002088800000 [3, 7, 19, 33, 49] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_33330033cccc00cc_7_0 : List Nat := [0x8c00c1041043840, 0x9400c20c1041043, 0xc3943880082083, 0x418000c3803800, 0x1042061001081, 0x100063001062061, 0x448c00c40e5003, 0x42042102125002, 0x450620010818c0, 0x802800081801800, 0x10810450a2002, 0x63062001042063, 0x800081061061001, 0x2882880082802]
def trace_33330033cccc00cc_7 : List Nat := trace_33330033cccc00cc_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33330033cccc00cc_7 : LowU true 0x33330033cccc00cc target 7 :=
  prove_lowU_T true false 0x33330033cccc00cc target 0x11130013440c008c [6, 22, 23, 27, 31, 37, 53, 57, 61] [0x40, 0x400000, 0x800000, 0x8000000, 0x80000000, 0x2000000000, 0x20000000000000, 0x200000000000000, 0x2000000000000000] [0x33000000cc, 0x30300030c0c000c0, 0xcccc00cc, 0x33330000cccc0000, 0x2222002288880088] [4, 5, 5, 4, 3] 6 trace_33330033cccc00cc_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_33000000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_30300030c0c000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc00cc_5⟩, ⟨⟨by decide, by decide, by decide, f_33330000cccc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_2222002288880088_3⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4040004c4c400c4_5 : LowU true 0x4040004c4c400c4 target 5 :=
  prove_lowU true true 0x4040004c4c400c4 target 0x404000480c00040 [2, 7, 18, 26, 30] [0xc0c000c0] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c000c0_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c400c4_4 : LowU true 0xc4c400c4 target 4 :=
  prove_lowU true false 0xc4c400c4 target 0x44040084 [6, 22, 23, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0c000c0_4 : LowU true 0xc0c0c000c0 target 4 :=
  prove_lowU true true 0xc0c0c000c0 target 0xc080c00040 [7, 30] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c4c400c4_5 : LowU true 0xc4c4c400c4 target 5 :=
  prove_lowU true true 0xc4c4c400c4 target 0xc480c00040 [2, 7, 18, 26, 30] [0xc0c0c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c40000c4c40000_4 : LowU true 0xc4c40000c4c40000 target 4 :=
  prove_lowU true true 0xc4c40000c4c40000 target 0x84c4000080c00000 [18, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80800080c4c400c4_5 : LowU true 0x80800080c4c400c4 target 5 :=
  prove_lowU true true 0x80800080c4c400c4 target 0x8080008080c00040 [2, 7, 18, 26, 30] [0xc4c400c4] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c4c400c4_4⟩, True.intro⟩ (by decide +kernel)

def trace_c4000000c4c400c4_5_0 : List Nat := [0x840800800000800, 0x800900800800800, 0x800800800800880, 0x8c0800800800840, 0x800800880840800, 0x8c0800840800840, 0x900800840840800, 0x800840800880800, 0x8c0800900800900, 0x880800900800]
def trace_c4000000c4c400c4_5 : List Nat := trace_c4000000c4c400c4_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4000000c4c400c4_5 : LowU true 0xc4000000c4c400c4 target 5 :=
  prove_lowU_T true false 0xc4000000c4c400c4 target 0x4000000044040084 [6, 22, 23, 31, 58, 63] [0x40, 0x400000, 0x800000, 0x80000000, 0x400000000000000, 0x8000000000000000] [] [] 4 trace_c4000000c4c400c4_5
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c400c400c400c4_3 : LowU true 0xc400c400c400c4 target 3 :=
  prove_lowU true true 0xc400c400c400c4 target 0xc400c400c00040 [2, 7, 18] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444004444440044_3 : LowU true 0x4444004444440044 target 3 :=
  prove_lowU true true 0x4444004444440044 target 0x444004400400040 [2, 18, 26, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4000000c4000000_2 : LowU true 0xc4000000c4000000 target 2 :=
  prove_lowU true false 0xc4000000c4000000 target 0x4000000044000000 [31, 58, 63] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4800080c4800080_4 : LowU true 0xc4800080c4800080 target 4 :=
  prove_lowU true true 0xc4800080c4800080 target 0x8480008080800000 [7, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_c4c400c4c4c400c4_6_0 : List Nat := [0x45083088083084, 0x800107041046041, 0x10a121004144144, 0x5260005844840, 0xa26100c1452e5, 0x20c026100a2e4, 0x8802453059000a3, 0x6400104016200b, 0x2000c800120004, 0x160023]
def trace_c4c400c4c4c400c4_6 : List Nat := trace_c4c400c4c4c400c4_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c400c4c4c400c4_6 : LowU true 0xc4c400c4c4c400c4 target 6 :=
  prove_lowU_T true true 0xc4c400c4c4c400c4 target 0x84c400c480c00040 [2, 7, 18, 26, 30, 62] [0x4, 0x80, 0x40000, 0x4000000, 0x40000000, 0x4000000000000000] [0x4040004c4c400c4, 0xc4c400c4, 0xc4c4c400c4, 0xc4c40000c4c40000, 0xc0c000c0c0c000c0, 0x80800080c4c400c4, 0xc40000c4c40000c4, 0xc4000000c4c400c4, 0xc400c400c400c4, 0x4444004444440044, 0xc4000000c4000000, 0xc4800080c4800080] [5, 4, 5, 4, 4, 5, 5, 5, 3, 3, 2, 4] 5 trace_c4c400c4c4c400c4_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4040004c4c400c4_5⟩, ⟨⟨by decide, by decide, by decide, f_c4c400c4_4⟩, ⟨⟨by decide, by decide, by decide, f_c4c4c400c4_5⟩, ⟨⟨by decide, by decide, by decide, f_c4c40000c4c40000_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c000c0c0c000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_80800080c4c400c4_5⟩, ⟨⟨by decide, by decide, by decide, f_c40000c4c40000c4_5⟩, ⟨⟨by decide, by decide, by decide, f_c4000000c4c400c4_5⟩, ⟨⟨by decide, by decide, by decide, f_c400c400c400c4_3⟩, ⟨⟨by decide, by decide, by decide, f_4444004444440044_3⟩, ⟨⟨by decide, by decide, by decide, f_c4000000c4000000_2⟩, ⟨⟨by decide, by decide, by decide, f_c4800080c4800080_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
