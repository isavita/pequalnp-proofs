import RowSlice0163

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5050404000004040_2 : LowU true 0x5050404000004040 target 2 :=
  prove_lowU true false 0x5050404000004040 target 0x5010400000000000 [6, 14, 38, 54] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_50f040c0000040c0_5_0 : List Nat := [0x800820800103840, 0x83840120800803, 0xc38c0080840082, 0x41880880060003, 0x1020002040002, 0x20020022020, 0x8000420000a1, 0x10a0021000020, 0x81123001040022, 0x44120004022001, 0x44880041000041, 0x800082080002041, 0xa1020001041840, 0x41]
def trace_50f040c0000040c0_5 : List Nat := trace_50f040c0000040c0_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50f040c0000040c0_5 : LowU true 0x50f040c0000040c0 target 5 :=
  prove_lowU_T true true 0x50f040c0000040c0 target 0xe000c000004040 [7, 46, 52, 60, 62] [0x80, 0x400000000000, 0x10000000000000, 0x1000000000000000, 0x4000000000000000] [0x40c0000040c0, 0xf000c0000000c0, 0x50f0000000000000, 0x5050404000004040] [3, 3, 2, 2] 4 trace_50f040c0000040c0_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_40c0000040c0_3⟩, ⟨⟨by decide, by decide, by decide, f_f000c0000000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_50f0000000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_5050404000004040_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

def trace_55ff44cc000044cc_7_0 : List Nat := [0x838400828a0002, 0x820005106184082, 0x880143143800145, 0xa5002102880040, 0x2882880085085, 0x1061010810400a6, 0x146106106106105, 0x5800164005800, 0x1841841441840a4, 0x905900160160005, 0x940082102880041, 0x42940045082142, 0x106045106101081, 0x1141045940041]
def trace_55ff44cc000044cc_7 : List Nat := trace_55ff44cc000044cc_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55ff44cc000044cc_7 : LowU true 0x55ff44cc000044cc target 7 :=
  prove_lowU_T true true 0x55ff44cc000044cc target 0x4ec04cc00004040 [2, 3, 7, 10, 46, 48, 49, 52, 56, 60, 62] [0x4, 0x8, 0x80, 0x400, 0x400000000000, 0x1000000000000, 0x2000000000000, 0x10000000000000, 0x100000000000000, 0x1000000000000000, 0x4000000000000000] [0x44cc000044cc, 0x5555444400004444, 0x55ff000000000000, 0x5500440000004400, 0x50f040c0000040c0, 0xff00cc000000cc] [5, 5, 4, 4, 5, 5] 6 trace_55ff44cc000044cc_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44cc000044cc_5⟩, ⟨⟨by decide, by decide, by decide, f_5555444400004444_5⟩, ⟨⟨by decide, by decide, by decide, f_55ff000000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_5500440000004400_4⟩, ⟨⟨by decide, by decide, by decide, f_50f040c0000040c0_5⟩, ⟨⟨by decide, by decide, by decide, f_ff00cc000000cc_5⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_330000000000cc00_4 : LowU true 0x330000000000cc00 target 4 :=
  prove_lowU true false 0x330000000000cc00 target 0x1100000000008c00 [14, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_303000000000c0c0_3 : LowU true 0x303000000000c0c0 target 3 :=
  prove_lowU true false 0x303000000000c0c0 target 0x1010000000008080 [6, 14, 53, 61] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222000000008888_2 : LowU true 0x2222000000008888 target 2 :=
  prove_lowU true false 0x2222000000008888 target 0x2000000008888 [53, 57, 61] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_303000000000c0c_2 : LowU true 0x303000000000c0c target 2 :=
  prove_lowU true false 0x303000000000c0c target 0x103000000000c0c [57] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
