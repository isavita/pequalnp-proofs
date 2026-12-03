import RowSlice0130

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c000c000c000c0_4 : LowU true 0xc0c000c000c000c0 target 4 :=
  prove_lowU true true 0xc0c000c000c000c0 target 0x80c000c000c00040 [7, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc000c000c000c0_5 : LowU true 0xccc000c000c000c0 target 5 :=
  prove_lowU true true 0xccc000c000c000c0 target 0x8cc000c000c00040 [7, 62] [0xc0c000c000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c000c000c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc000c0_3 : LowU true 0xccc000c0 target 3 :=
  prove_lowU true true 0xccc000c0 target 0x88c00040 [7, 26, 30] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40400040c0c000c0_3 : LowU true 0x40400040c0c000c0 target 3 :=
  prove_lowU true true 0x40400040c0c000c0 target 0x40004080c00040 [7, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44400000ccc00000_3 : LowU true 0x44400000ccc00000 target 3 :=
  prove_lowU true true 0x44400000ccc00000 target 0x440000088c00000 [26, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44400040ccc000c0_5 : LowU true 0x44400040ccc000c0 target 5 :=
  prove_lowU true true 0x44400040ccc000c0 target 0x440004088c00040 [7, 26, 30, 62] [0xccc000c0, 0x40400040c0c000c0, 0x44400000ccc00000, 0x44000000cc000000] [3, 3, 3, 2] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ccc000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_40400040c0c000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_44400000ccc00000_3⟩, ⟨⟨by decide, by decide, by decide, f_44000000cc000000_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000ccc00000_3 : LowU true 0xcc000000ccc00000 target 3 :=
  prove_lowU true true 0xcc000000ccc00000 target 0x8c00000088c00000 [26, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000000c0c000c0_3 : LowU true 0xc0000000c0c000c0 target 3 :=
  prove_lowU true true 0xc0000000c0c000c0 target 0x8000000080c00040 [7, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0000000c000000_2 : LowU true 0xcc0000000c000000 target 2 :=
  prove_lowU true true 0xcc0000000c000000 target 0x8c00000008000000 [26, 62] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cc000000ccc000c0_5_0 : List Nat := [0x800081081000800, 0x85082800060001, 0x4800800840800, 0x101800000840121, 0x848000600010c1, 0x8000a10028c0085, 0x60001800840800, 0x600018408c0800, 0x28c0085084800, 0x8401210040a1]
def trace_cc000000ccc000c0_5 : List Nat := trace_cc000000ccc000c0_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000ccc000c0_5 : LowU true 0xcc000000ccc000c0 target 5 :=
  prove_lowU_T true true 0xcc000000ccc000c0 target 0x8c00000088c00040 [7, 26, 30, 62] [0x80, 0x4000000, 0x40000000, 0x4000000000000000] [0xcc000000cc000000, 0xccc000c0, 0xcc000000ccc00000, 0xc0000000c0c000c0, 0xcc0000000c000000] [2, 3, 3, 3, 2] 4 trace_cc000000ccc000c0_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc000000cc000000_2⟩, ⟨⟨by decide, by decide, by decide, f_ccc000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_cc000000ccc00000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0000000c0c000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_cc0000000c000000_2⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000c000c000c0_2 : LowU true 0xc000c000c000c0 target 2 :=
  prove_lowU true true 0xc000c000c000c0 target 0xc000c000c00040 [7] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40c000c040c000c0_3 : LowU true 0x40c000c040c000c0 target 3 :=
  prove_lowU true true 0x40c000c040c000c0 target 0xc000c000c00040 [7, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8000c0008000c0_2 : LowU true 0x8000c0008000c0 target 2 :=
  prove_lowU true true 0x8000c0008000c0 target 0x8000c000800040 [7] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44c0008044c00080_4 : LowU true 0x44c0008044c00080 target 4 :=
  prove_lowU true true 0x44c0008044c00080 target 0x4c0008000c00000 [7, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444000c0444000c0_4 : LowU true 0x444000c0444000c0 target 4 :=
  prove_lowU true true 0x444000c0444000c0 target 0x44000c000400040 [7, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44c000c044c000c0_5 : LowU true 0x44c000c044c000c0 target 5 :=
  prove_lowU true true 0x44c000c044c000c0 target 0x4c000c000c00040 [7, 26, 30, 62] [0xc000c000c000c0, 0x40c000c040c000c0, 0x8000c0008000c0, 0x44c0008044c00080, 0x444000c0444000c0] [2, 3, 2, 4, 4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000c000c0_2⟩, ⟨⟨by decide, by decide, by decide, f_40c000c040c000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_8000c0008000c0_2⟩, ⟨⟨by decide, by decide, by decide, f_44c0008044c00080_4⟩, ⟨⟨by decide, by decide, by decide, f_444000c0444000c0_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc000c088800080_4 : LowU true 0xccc000c088800080 target 4 :=
  prove_lowU true true 0xccc000c088800080 target 0x8cc000c088800000 [7, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc000c0000000c0_4 : LowU true 0xccc000c0000000c0 target 4 :=
  prove_lowU true true 0xccc000c0000000c0 target 0x8cc000c000000040 [7, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000000ccc000c0_4 : LowU true 0xc000000ccc000c0 target 4 :=
  prove_lowU true true 0xc000000ccc000c0 target 0xc00000088c00040 [7, 26, 30] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0ccc000c0_4 : LowU true 0xc0ccc000c0 target 4 :=
  prove_lowU true true 0xc0ccc000c0 target 0xc088c00040 [7, 26, 30] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
