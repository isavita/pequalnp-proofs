import RowSlice0002

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40444000c0ccc00_6 : LowU true 0x40444000c0ccc00 target 6 :=
  prove_lowU true false 0x40444000c0ccc00 target 0x4000040c8c00 [14, 27, 42, 50, 58] [0x44000000cc00] [4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44000000cc00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40404000c0c0c000_5 : LowU true 0x40404000c0c0c000 target 5 :=
  prove_lowU true true 0x40404000c0c0c000 target 0x40000080c04000 [15, 30, 46, 62] [0xc0c0c000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40404000c8c8c800_6 : LowU true 0x40404000c8c8c800 target 6 :=
  prove_lowU true false 0x40404000c8c8c800 target 0x4000400040088800 [14, 22, 23, 27, 31, 54] [0xc8c8c800] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8c8c800_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400000044440000_3 : LowU true 0x4400000044440000 target 3 :=
  prove_lowU true false 0x4400000044440000 target 0x4000000044040000 [22, 58] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44000000cc880000_4 : LowU true 0x44000000cc880000 target 4 :=
  prove_lowU true false 0x44000000cc880000 target 0x4000000044080000 [23, 27, 31, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44000000cc000000_2 : LowU true 0x44000000cc000000 target 2 :=
  prove_lowU true false 0x44000000cc000000 target 0x4000000044000000 [27, 31, 58] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44000000cccc0000_5 : LowU true 0x44000000cccc0000 target 5 :=
  prove_lowU true false 0x44000000cccc0000 target 0x40000000440c0000 [22, 23, 27, 31, 58] [0xcccc0000, 0x4400000044440000, 0x44000000cc880000, 0x44000000cc000000] [3, 3, 4, 2] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_4400000044440000_3⟩, ⟨⟨by decide, by decide, by decide, f_44000000cc880000_4⟩, ⟨⟨by decide, by decide, by decide, f_44000000cc000000_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44440000cccc0000_5 : LowU true 0x44440000cccc0000 target 5 :=
  prove_lowU true true 0x44440000cccc0000 target 0x444000088c00000 [18, 19, 26, 30, 62] [0x44000000cccc0000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44000000cccc0000_5⟩, True.intro⟩ (by decide +kernel)

def trace_4444000088880000_5_0 : List Nat := [0x20020000861840, 0x20021020021, 0x21020021021021, 0x20021020021020, 0x840800800020820, 0x840800800800840, 0x840800800800840, 0x821800800840800, 0x20020021000, 0x20021020000020, 0x21020021020020, 0x840800021820020, 0x800840800840800, 0x800840000800000, 0x861840800800, 0x20021020021020, 0x21021021000020, 0x20820021020020, 0x800840840800800, 0x800800840800800, 0x821800840840, 0x20000020021, 0x20020021020020, 0x800800021820021, 0x800840800000000, 0x861840840800800, 0x21020020021000, 0x21021000020020, 0x800800840020820, 0x840840800800840, 0x20000821800, 0x20020021020000, 0x800021820, 0x840800800]
def trace_4444000088880000_5 : List Nat := trace_4444000088880000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444000088880000_5 : LowU true 0x4444000088880000 target 5 :=
  prove_lowU_T true true 0x4444000088880000 target 0x444000088800000 [19, 62] [0x80000, 0x4000000000000000] [] [] 4 trace_4444000088880000_5
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444440088888800_6 : LowU true 0x4444440088888800 target 6 :=
  prove_lowU true true 0x4444440088888800 target 0x444040088800000 [11, 15, 19, 46, 62] [0x4444000088880000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000088880000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444400000c0c0000_4 : LowU true 0x444400000c0c0000 target 4 :=
  prove_lowU true false 0x444400000c0c0000 target 0x40000000040c0000 [27, 50, 54, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444444000c0c0c00_5 : LowU true 0x444444000c0c0c00 target 5 :=
  prove_lowU true false 0x444444000c0c0c00 target 0x40004000040c0c00 [27, 42, 50, 54, 58] [0x444400000c0c0000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400000c0c0000_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
