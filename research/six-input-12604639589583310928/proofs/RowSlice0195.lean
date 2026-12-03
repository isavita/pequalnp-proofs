import RowSlice0194

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4004400440044004_4 : LowU true 0x4004400440044004 target 4 :=
  prove_lowU true false 0x4004400440044004 target 0x4000400040040004 [14, 34, 50] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40044004c00cc00c_6 : LowU true 0x40044004c00cc00c target 6 :=
  prove_lowU true false 0x40044004c00cc00c target 0x40004000400c800c [14, 31, 34, 50] [0xc00cc00c, 0x4004400440044004, 0x40004000c000c000] [4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00cc00c_4⟩, ⟨⟨by decide, by decide, by decide, f_4004400440044004_4⟩, ⟨⟨by decide, by decide, by decide, f_40004000c000c000_4⟩, True.intro⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404400004044_3 : LowU true 0x404400004044 target 3 :=
  prove_lowU true true 0x404400004044 target 0x4400004040 [2, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40448088c0cc_5 : LowU true 0x40448088c0cc target 5 :=
  prove_lowU true false 0x40448088c0cc target 0x40000008808c [6, 14, 23, 31, 34, 38] [0x404400004044] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_404400004044_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40440000c0cc_4 : LowU true 0x40440000c0cc target 4 :=
  prove_lowU true false 0x40440000c0cc target 0x40000000808c [6, 14, 34, 38] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4044404440444044_4 : LowU true 0x4044404440444044 target 4 :=
  prove_lowU true true 0x4044404440444044 target 0x44004400404040 [2, 18, 30, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40440000c0cc8088_4 : LowU true 0x40440000c0cc8088 target 4 :=
  prove_lowU true false 0x40440000c0cc8088 target 0x40000000400c8088 [22, 23, 31, 50, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44004400cc00cc_3 : LowU true 0x44004400cc00cc target 3 :=
  prove_lowU true true 0x44004400cc00cc target 0x44004400c00040 [2, 3, 7, 18, 19] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4044404480888088_4 : LowU true 0x4044404480888088 target 4 :=
  prove_lowU true false 0x4044404480888088 target 0x4000400000088088 [23, 31, 34, 38, 50, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_40444044c0ccc0cc_7_0 : List Nat := [0x1c832100c040900, 0x3033200039cc840, 0x1c910c10c880103, 0xc98c00e4263009, 0x842442650040c9, 0x41182085082085, 0x2098001c9909840, 0x8c00c70248e2008, 0x2811c12800040c9, 0x440650010c11c1, 0x820a0002241800, 0x87282085082087, 0x2811c1284261007, 0x440650010c11c1, 0x820a0002241800, 0x142082142082980, 0x30e38c00c6082, 0x1008001030c3260, 0x480610019c1940, 0x11010c1940043, 0x84008214204b060, 0x22000b8a0007862, 0x1040c30c00e1021, 0x8000c38c00c0001, 0x41043840800800, 0x210018002c7840, 0x8001040e0020020, 0x419c1940104109, 0x940043041201840, 0x1018000440410c1, 0x82142082142041, 0x6]
def trace_40444044c0ccc0cc_7 : List Nat := trace_40444044c0ccc0cc_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40444044c0ccc0cc_7 : LowU true 0x40444044c0ccc0cc target 7 :=
  prove_lowU_T true false 0x40444044c0ccc0cc target 0x40004000400c808c [6, 14, 22, 23, 31, 34, 38, 50, 54] [0x40, 0x4000, 0x400000, 0x800000, 0x80000000, 0x400000000, 0x4000000000, 0x4000000000000, 0x40000000000000] [0xc0ccc0cc, 0x40444000c0ccc000, 0x40404040c0c0c0c0, 0x40004000c000c000, 0x40004044c000c0cc, 0x40044004c00cc00c, 0x40448088c0cc, 0x40440000c0cc, 0x4044404440444044, 0x40440000c0cc8088, 0x44004400cc00cc, 0x4044404480888088] [5, 6, 5, 4, 6, 6, 5, 4, 4, 4, 3, 4] 6 trace_40444044c0ccc0cc_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0ccc0cc_5⟩, ⟨⟨by decide, by decide, by decide, f_40444000c0ccc000_6⟩, ⟨⟨by decide, by decide, by decide, f_40404040c0c0c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_40004000c000c000_4⟩, ⟨⟨by decide, by decide, by decide, f_40004044c000c0cc_6⟩, ⟨⟨by decide, by decide, by decide, f_40044004c00cc00c_6⟩, ⟨⟨by decide, by decide, by decide, f_40448088c0cc_5⟩, ⟨⟨by decide, by decide, by decide, f_40440000c0cc_4⟩, ⟨⟨by decide, by decide, by decide, f_4044404440444044_4⟩, ⟨⟨by decide, by decide, by decide, f_40440000c0cc8088_4⟩, ⟨⟨by decide, by decide, by decide, f_44004400cc00cc_3⟩, ⟨⟨by decide, by decide, by decide, f_4044404480888088_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
