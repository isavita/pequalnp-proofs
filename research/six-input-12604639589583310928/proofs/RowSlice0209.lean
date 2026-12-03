import RowSlice0208

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_3300cc00cc00_6_0 : List Nat := [0x842840081042840, 0x800082802800082, 0x2842840082802, 0x80063001060060, 0x420a18400a0800, 0x8008208008e1840, 0x8e08008e0800821, 0x810418c0021840, 0x820020022002800, 0x20002840080000, 0x63001063861021, 0x1060060001063, 0x60000002023820, 0x18c0060001840, 0x800082081800061, 0x8008000a1002082, 0x60020002840, 0x418000a1020002, 0x20001041061001, 0x800840800063020, 0x808218008c0800, 0x800063022002800, 0x20023021020001, 0x8000a1002020820, 0x840800080001800, 0x800041041060002, 0x1880060020001, 0x23861022021023, 0x18c08400a0002, 0x800800060]
def trace_3300cc00cc00_6 : List Nat := trace_3300cc00cc00_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3300cc00cc00_6 : LowU true 0x3300cc00cc00 target 6 :=
  prove_lowU_T true false 0x3300cc00cc00 target 0x130044008c00 [14, 27, 31, 45] [0x4000, 0x8000000, 0x80000000, 0x200000000000] [0xcc00cc00, 0x33000000cc00] [4, 4] 5 trace_3300cc00cc00_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_33000000cc00_4⟩, True.intro⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_30302020c0c08080_4 : LowU true 0x30302020c0c08080 target 4 :=
  prove_lowU true true 0x30302020c0c08080 target 0x2020202080c00000 [7, 15, 30, 52, 60] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33002200cc0088_4 : LowU true 0x33002200cc0088 target 4 :=
  prove_lowU true false 0x33002200cc0088 target 0x130002000c0088 [22, 23, 37, 53] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc8888_4 : LowU true 0xcccc8888 target 4 :=
  prove_lowU true false 0xcccc8888 target 0x440c8888 [22, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222222288888888_4 : LowU true 0x2222222288888888 target 4 :=
  prove_lowU true false 0x2222222288888888 target 0x2020200088888 [23, 27, 31, 37, 45, 53, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33332222cccc8888_6 : LowU true 0x33332222cccc8888 target 6 :=
  prove_lowU true false 0x33332222cccc8888 target 0x11130202440c8888 [22, 23, 27, 31, 37, 45, 53, 57, 61] [0x30302020c0c08080, 0x33002200cc0088, 0xcccc8888, 0x33330000cccc0000, 0x2222222288888888] [4, 4, 4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30302020c0c08080_4⟩, ⟨⟨by decide, by decide, by decide, f_33002200cc0088_4⟩, ⟨⟨by decide, by decide, by decide, f_cccc8888_4⟩, ⟨⟨by decide, by decide, by decide, f_33330000cccc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_2222222288888888_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
