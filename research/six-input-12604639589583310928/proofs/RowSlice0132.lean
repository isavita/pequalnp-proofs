import RowSlice0131

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc800080cc800080_4 : LowU true 0xcc800080cc800080 target 4 :=
  prove_lowU true true 0xcc800080cc800080 target 0x8c80008088800000 [7, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000c00cc000c0_4 : LowU true 0xcc000c00cc000c0 target 4 :=
  prove_lowU true true 0xcc000c00cc000c0 target 0xcc000c008c00040 [7, 26] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000c00c0000c0_4 : LowU true 0xc0000c00c0000c0 target 4 :=
  prove_lowU true true 0xc0000c00c0000c0 target 0xc0000c008000040 [7, 26] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4000404c400040_3 : LowU true 0x4c4000404c400040 target 3 :=
  prove_lowU true true 0x4c4000404c400040 target 0xc40004008400040 [26, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_ccc000c0ccc000c0_6_0 : List Nat := [0x2c114208214a145, 0x24d3c3104108042, 0x4800104007840, 0x8008002e2000020, 0x241186187047041, 0x181183187389041, 0x18634e820800401, 0x8001840046046, 0x4093600041040c0, 0x186360004104800, 0xd2e2001101046, 0x3830c32ca321000, 0x3d004704118618d, 0x4e1a200d]
def trace_ccc000c0ccc000c0_6 : List Nat := trace_ccc000c0ccc000c0_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc000c0ccc000c0_6 : LowU true 0xccc000c0ccc000c0 target 6 :=
  prove_lowU_T true true 0xccc000c0ccc000c0 target 0x8cc000c088c00040 [7, 26, 30, 62] [0x80, 0x4000000, 0x40000000, 0x4000000000000000] [0xc0c000c0c0c000c0, 0xccc000c000c000c0, 0xcc0000c0cc0000c0, 0x44400040ccc000c0, 0xcc000000ccc000c0, 0x44c000c044c000c0, 0xcc000000cc000000, 0xccc000c088800080, 0x444000c0444000c0, 0xccc000c0000000c0, 0xc000000ccc000c0, 0xc0ccc000c0, 0xcc800080cc800080, 0xcc000c00cc000c0, 0xc0000c00c0000c0, 0x4c4000404c400040] [4, 5, 5, 5, 5, 5, 2, 4, 4, 4, 4, 4, 4, 4, 4, 3] 5 trace_ccc000c0ccc000c0_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c000c0c0c000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_ccc000c000c000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cc0000c0cc0000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_44400040ccc000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cc000000ccc000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_44c000c044c000c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cc000000_2⟩, ⟨⟨by decide, by decide, by decide, f_ccc000c088800080_4⟩, ⟨⟨by decide, by decide, by decide, f_444000c0444000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_ccc000c0000000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_c000000ccc000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_c0ccc000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_cc800080cc800080_4⟩, ⟨⟨by decide, by decide, by decide, f_cc000c00cc000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_c0000c00c0000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_4c4000404c400040_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc00cc_4 : LowU true 0xccc00cc target 4 :=
  prove_lowU true false 0xccc00cc target 0x40c008c [6, 22, 23, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44000000cc880088_5 : LowU true 0x44000000cc880088 target 5 :=
  prove_lowU true false 0x44000000cc880088 target 0x4000000044080088 [23, 27, 31, 58] [0x44000000cc880000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44000000cc880000_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
