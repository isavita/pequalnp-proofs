import RowSlice0129

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00000c0c00000c0_4 : LowU true 0xc00000c0c00000c0 target 4 :=
  prove_lowU true true 0xc00000c0c00000c0 target 0x800000c080000040 [7, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0000cc_4 : LowU true 0xcc0000cc target 4 :=
  prove_lowU true false 0xcc0000cc target 0x4400008c [6, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0000c0cc0000c0_5 : LowU true 0xcc0000c0cc0000c0 target 5 :=
  prove_lowU true true 0xcc0000c0cc0000c0 target 0x8c0000c088000040 [7, 26, 30, 62] [0xc00000c0c00000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00000c0c00000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0000ccc00000c0_5 : LowU true 0xcc0000ccc00000c0 target 5 :=
  prove_lowU true true 0xcc0000ccc00000c0 target 0x8c0000cc80000040 [7, 30, 62] [0xc00000c0c00000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00000c0c00000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc0000cc_5 : LowU true 0xcccc0000cc target 5 :=
  prove_lowU true true 0xcccc0000cc target 0xcc88000040 [2, 3, 7, 26, 30] [0xcc0000cc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc0000cc_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44000044cc0000cc_5 : LowU true 0x44000044cc0000cc target 5 :=
  prove_lowU true false 0x44000044cc0000cc target 0x400000004400008c [6, 27, 31, 34, 38, 58] [0xcc0000cc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc0000cc_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_88000088cc0000cc_5 : LowU true 0x88000088cc0000cc target 5 :=
  prove_lowU true true 0x88000088cc0000cc target 0x8800008888000040 [2, 3, 7, 26, 30] [0xcc0000cc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc0000cc_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00000ccc00000cc_5 : LowU true 0xc00000ccc00000cc target 5 :=
  prove_lowU true true 0xc00000ccc00000cc target 0x800000cc80000040 [2, 3, 7, 30, 62] [0xc00000c0c00000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00000c0c00000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000cc0000cc_5 : LowU true 0xcc000000cc0000cc target 5 :=
  prove_lowU true false 0xcc000000cc0000cc target 0x400000004400008c [6, 27, 31, 58, 59, 63] [0xcc0000cc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc0000cc_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c40000c4c40000c4_5 : LowU true 0xc40000c4c40000c4 target 5 :=
  prove_lowU true true 0xc40000c4c40000c4 target 0x840000c480000040 [2, 7, 26, 30, 62] [0xc00000c0c00000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00000c0c00000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400004444000044_3 : LowU true 0x4400004444000044 target 3 :=
  prove_lowU true false 0x4400004444000044 target 0x4000000044000004 [6, 34, 38, 58] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00000c0c00000c_2 : LowU true 0xc00000c0c00000c target 2 :=
  prove_lowU true true 0xc00000c0c00000c target 0xc00000c08000000 [2, 3, 26] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_4c00004c4c00004c_5_0 : List Nat := [0x8008218000a4880, 0x8a00010a1800824, 0x23021001021001, 0x22020021020020, 0x20021020024020, 0x1060021020022, 0x20020022000923, 0x60001840800060, 0x30e3001840800, 0x920003820023023, 0x840800040820003, 0x20022020020001, 0x18400600030e2, 0x800063021020, 0x2062020020022, 0x600020828000a0, 0x230a2001042840, 0x8200030a1003820, 0x20021000061023, 0x20000021020020, 0x60]
def trace_4c00004c4c00004c_5 : List Nat := trace_4c00004c4c00004c_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c00004c4c00004c_5 : LowU true 0x4c00004c4c00004c target 5 :=
  prove_lowU_T true true 0x4c00004c4c00004c target 0xc00004c08000040 [2, 3, 26, 30, 62] [0x4, 0x8, 0x4000000, 0x40000000, 0x4000000000000000] [0x4400004444000044, 0x4c0000004c000000, 0xc00000c0c00000c] [3, 2, 2] 4 trace_4c00004c4c00004c_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400004444000044_3⟩, ⟨⟨by decide, by decide, by decide, f_4c0000004c000000_2⟩, ⟨⟨by decide, by decide, by decide, f_c00000c0c00000c_2⟩, True.intro⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000088cc000088_4 : LowU true 0xcc000088cc000088 target 4 :=
  prove_lowU true true 0xcc000088cc000088 target 0x8c00008888000000 [3, 7, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000044cc000044_4 : LowU true 0xcc000044cc000044 target 4 :=
  prove_lowU true true 0xcc000044cc000044 target 0x8c00004488000040 [2, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_440000cc440000cc_4 : LowU true 0x440000cc440000cc target 4 :=
  prove_lowU true false 0x440000cc440000cc target 0x400000004400008c [6, 34, 35, 38, 39, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0000cccc0000cc_6 : LowU true 0xcc0000cccc0000cc target 6 :=
  prove_lowU true true 0xcc0000cccc0000cc target 0x8c0000cc88000040 [2, 3, 7, 26, 30, 62] [0xc00000c0c00000c0, 0xcc0000cc, 0xcc0000c0cc0000c0, 0xcc0000ccc00000c0, 0xcccc0000cc, 0x44000044cc0000cc, 0x88000088cc0000cc, 0xc00000ccc00000cc, 0xcc000000cc0000cc, 0xc40000c4c40000c4, 0x4c00004c4c00004c, 0x4400004444000044, 0xcc000088cc000088, 0xcc000044cc000044, 0x440000cc440000cc] [4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3, 4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00000c0c00000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_cc0000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_cc0000c0cc0000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cc0000ccc00000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc0000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_44000044cc0000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_88000088cc0000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_c00000ccc00000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cc0000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_c40000c4c40000c4_5⟩, ⟨⟨by decide, by decide, by decide, f_4c00004c4c00004c_5⟩, ⟨⟨by decide, by decide, by decide, f_4400004444000044_3⟩, ⟨⟨by decide, by decide, by decide, f_cc000088cc000088_4⟩, ⟨⟨by decide, by decide, by decide, f_cc000044cc000044_4⟩, ⟨⟨by decide, by decide, by decide, f_440000cc440000cc_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c000c0c0c000c0_4 : LowU true 0xc0c000c0c0c000c0 target 4 :=
  prove_lowU true true 0xc0c000c0c0c000c0 target 0x80c000c080c00040 [7, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
