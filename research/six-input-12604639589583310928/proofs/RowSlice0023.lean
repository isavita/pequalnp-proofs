import RowSlice0022

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_cc00c000ccccc0c0_8_0 : List Nat := [0x1800041081800, 0x8b08b08608b086, 0x8028000822c2900, 0x2c60c614108a082, 0xcb8cb8c0041141, 0x31cb2c820b880, 0x1818000412e32e2, 0x8800418c1880041, 0x8c1800049041101, 0xa10020860a4001, 0x20840a10020a1, 0xa10a10020a40a4, 0xc6806800142282, 0x65001020820007, 0x8b0a40022cb04b, 0x18c0c30c50c30c3, 0x9220031c48c4800, 0x8c0065065001023, 0xa60028428408c1, 0x1071471c70a6]
def trace_cc00c000ccccc0c0_8 : List Nat := trace_cc00c000ccccc0c0_8_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c000ccccc0c0_8 : LowU true 0xcc00c000ccccc0c0 target 8 :=
  prove_lowU_T true true 0xcc00c000ccccc0c0 target 0x8c00800088c04040 [7, 15, 18, 19, 26, 30, 46, 62] [0x80, 0x8000, 0x40000, 0x80000, 0x4000000, 0x40000000, 0x400000000000, 0x4000000000000000] [0xcc00c000cc00c000, 0xccccc0c0, 0x4400c0004444c0c0, 0xc000c000c0c0c0c0, 0xc00c0000c0cc0c0, 0xcc000000cccc0000, 0x4c0040004c4c4040, 0x4400400044444040, 0x4400400044cc40c0, 0xcc00c00044444040, 0xc0000000c0c0, 0x8800c0008888c0c0] [6, 6, 6, 5, 6, 5, 6, 5, 6, 6, 3, 5] 7 trace_cc00c000ccccc0c0_8
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00c000cc00c000_6⟩, ⟨⟨by decide, by decide, by decide, f_ccccc0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_4400c0004444c0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_c000c000c0c0c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c00c0000c0cc0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cccc0000_5⟩, ⟨⟨by decide, by decide, by decide, f_4c0040004c4c4040_6⟩, ⟨⟨by decide, by decide, by decide, f_4400400044444040_5⟩, ⟨⟨by decide, by decide, by decide, f_4400400044cc40c0_6⟩, ⟨⟨by decide, by decide, by decide, f_cc00c00044444040_6⟩, ⟨⟨by decide, by decide, by decide, f_c0000000c0c0_3⟩, ⟨⟨by decide, by decide, by decide, f_8800c0008888c0c0_5⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0f0f0c000c000_6 : LowU true 0xf0f0f0f0c000c000 target 6 :=
  prove_lowU true true 0xf0f0f0f0c000c000 target 0xa0e0a0e080004000 [15, 30, 36, 44, 46, 52, 60, 62] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0f0c0f0c000c000_6 : LowU true 0xc0f0c0f0c000c000 target 6 :=
  prove_lowU true true 0xc0f0c0f0c000c000 target 0x80e080e080004000 [15, 30, 36, 46, 52, 62] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50505050c000c000_6 : LowU true 0x50505050c000c000 target 6 :=
  prove_lowU true false 0x50505050c000c000 target 0x5010501040008000 [14, 31, 38, 54] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0c000c000_6 : LowU true 0xf0f0c000c000 target 6 :=
  prove_lowU true true 0xf0f0c000c000 target 0xa0e080004000 [15, 30, 36, 44, 46] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0f00000c000_5 : LowU true 0xc0f00000c000 target 5 :=
  prove_lowU true true 0xc0f00000c000 target 0x80e000004000 [15, 36, 46] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c000cc00c000_5 : LowU true 0xcc00c000cc00c000 target 5 :=
  prove_lowU true true 0xcc00c000cc00c000 target 0x8c00800088004000 [15, 26, 30, 46, 62] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
