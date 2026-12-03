import RowSlice0167

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cfcfcfcf00000000_6 : LowU true 0xcfcfcfcf00000000 target 6 :=
  prove_lowU true true 0xcfcfcfcf00000000 target 0x8ecc8ccc00000000 [32, 33, 40, 41, 46, 48, 49, 56, 62] [0xcfcfcf0000000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cfcfcf0000000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fafafafa00000000_6 : LowU true 0xfafafafa00000000 target 6 :=
  prove_lowU true true 0xfafafafa00000000 target 0xaae8a8e800000000 [33, 36, 41, 44, 46, 49, 52, 60, 62] [0xfafafa0000000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fafafa0000000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444000000004444_4 : LowU true 0x4444000000004444 target 4 :=
  prove_lowU true true 0x4444000000004444 target 0x444000000004040 [2, 10, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555000000004444_5 : LowU true 0x5555000000004444 target 5 :=
  prove_lowU true false 0x5555000000004444 target 0x5111000000000404 [6, 14, 50, 54, 58] [0x4444000000004444] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000000004444_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c000000000c0c0_4 : LowU true 0xc0c000000000c0c0 target 4 :=
  prove_lowU true true 0xc0c000000000c0c0 target 0x80c0000000004040 [7, 15, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f000000000c0c0_5 : LowU true 0xf0f000000000c0c0 target 5 :=
  prove_lowU true true 0xf0f000000000c0c0 target 0xa0e0000000004040 [7, 15, 52, 60, 62] [0xc0c000000000c0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c000000000c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc00000000cccc_5 : LowU true 0xcccc00000000cccc target 5 :=
  prove_lowU true true 0xcccc00000000cccc target 0x8ccc000000004040 [2, 3, 7, 10, 11, 15, 62] [0x4444000000004444] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000000004444_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff0000000000cc00_5 : LowU true 0xff0000000000cc00 target 5 :=
  prove_lowU true false 0xff0000000000cc00 target 0x5100000000008c00 [14, 57, 58, 59, 61, 63] [0xcc0000000000cc00] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc0000000000cc00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_333300000000cccc_5 : LowU true 0x333300000000cccc target 5 :=
  prove_lowU true false 0x333300000000cccc target 0x1113000000008c8c [6, 14, 53, 57, 61] [0x330000000000cc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_330000000000cc_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff00000000cccc_7 : LowU true 0xffff00000000cccc target 7 :=
  prove_lowU true false 0xffff00000000cccc target 0x5113000000008c8c [6, 14, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0x5555000000004444, 0xf0f000000000c0c0, 0xcccc00000000cccc, 0xff0000000000cc00, 0xffff000000000000, 0xff0000000000cc, 0x333300000000cccc] [5, 5, 5, 5, 5, 5, 5] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5555000000004444_5⟩, ⟨⟨by decide, by decide, by decide, f_f0f000000000c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc00000000cccc_5⟩, ⟨⟨by decide, by decide, by decide, f_ff0000000000cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_ffff000000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_ff0000000000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_333300000000cccc_5⟩, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3300550000004400_5 : LowU true 0x3300550000004400 target 5 :=
  prove_lowU true false 0x3300550000004400 target 0x1100510000000400 [14, 42, 57, 61] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)

def trace_2222444400000000_5_0 : List Nat := [0x20021000821800, 0x20000020000020, 0x21020020020021, 0x21020021020020, 0x800800840021820, 0x840800840800840, 0x800800840800, 0x861840800000800, 0x20021020020000, 0x20021000020021, 0x20021020020021, 0x800840020820021, 0x800840800840800, 0x840800840800840, 0x821800800800, 0x20000020021, 0x20020021020020, 0x21820020021021, 0x840800800800840, 0x800800000800800, 0x861840840000, 0x20021020021020, 0x21021020000020, 0x800840020820020, 0x840800800840840, 0x820800840800800, 0x20021021020000, 0x20020000021021, 0x840840800021861, 0x800800840840800, 0x20000860800, 0x20021020020000, 0x800020860, 0x800840800]
def trace_2222444400000000_5 : List Nat := trace_2222444400000000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222444400000000_5 : LowU true 0x2222444400000000 target 5 :=
  prove_lowU_T true true 0x2222444400000000 target 0x2220044400000000 [46, 49] [0x400000000000, 0x2000000000000] [] [] 4 trace_2222444400000000_5
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3333555500000000_5 : LowU true 0x3333555500000000 target 5 :=
  prove_lowU true false 0x3333555500000000 target 0x1113511100000000 [34, 38, 42, 53, 57, 61] [0x2222444400000000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2222444400000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33005500000044_4 : LowU true 0x33005500000044 target 4 :=
  prove_lowU true false 0x33005500000044 target 0x13001100000004 [6, 34, 38, 53] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_303050500000404_3 : LowU true 0x303050500000404 target 3 :=
  prove_lowU true false 0x303050500000404 target 0x103010100000404 [34, 42, 57] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3030505000004040_3 : LowU true 0x3030505000004040 target 3 :=
  prove_lowU true false 0x3030505000004040 target 0x1010501000000000 [6, 14, 38, 53, 61] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
