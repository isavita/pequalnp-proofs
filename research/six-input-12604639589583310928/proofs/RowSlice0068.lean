import RowSlice0067

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a2a2a2a280808080_4 : LowU true 0xa2a2a2a280808080 target 4 :=
  prove_lowU true true 0xa2a2a2a280808080 target 0xa2a0a0a080800000 [7, 15, 33, 41, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_e2e2e2e2c0c0c0c0_7_0 : List Nat := [0xc40c60c3183900, 0x439800c3103800, 0x1a0006102082141, 0x411a3006044104, 0x1a20061881a0001, 0x1010448c00461a2, 0x800104884800101, 0x82140063004204, 0x1c68801a01a0002, 0x1230041c4880106, 0x8801a0003203200, 0x1044041101046]
def trace_e2e2e2e2c0c0c0c0_7 : List Nat := trace_e2e2e2e2c0c0c0c0_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e2e2e2e2c0c0c0c0_7 : LowU true 0xe2e2e2e2c0c0c0c0 target 7 :=
  prove_lowU_T true true 0xe2e2e2e2c0c0c0c0 target 0xa2e0a0e080c04040 [7, 15, 30, 33, 41, 46, 49, 62] [0x80, 0x8000, 0x40000000, 0x200000000, 0x20000000000, 0x400000000000, 0x2000000000000, 0x4000000000000000] [0xc0c0c0c0c0c0c0c0, 0x40404040c0c0c0c0, 0xc0c0c0c0, 0xe200e200c000c000, 0xa2a2a2a2c0c0c0c0, 0xe2e20000c0c0, 0x4040404040404040, 0xa2a2a2a280808080] [5, 5, 4, 5, 6, 5, 2, 4] 6 trace_e2e2e2e2c0c0c0c0_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c0c0c0c0c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_40404040c0c0c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_e200e200c000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_a2a2a2a2c0c0c0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_e2e20000c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_4040404040404040_2⟩, ⟨⟨by decide, by decide, by decide, f_a2a2a2a280808080_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
