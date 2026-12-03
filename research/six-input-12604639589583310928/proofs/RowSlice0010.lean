import RowSlice0009

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_6666000000000000_5_0 : List Nat := [0x20020000861840, 0x20021020021, 0x21020021021021, 0x20021020021020, 0x840800800020820, 0x840800800800840, 0x840800800800840, 0x821800800840800, 0x20020021000, 0x20021020000020, 0x21020021020020, 0x840800021820020, 0x800840800840800, 0x800840000800000, 0x861840800800, 0x20021020021020, 0x21021021000020, 0x20820021020020, 0x800840840800800, 0x800800840800800, 0x821800840840, 0x20000020021, 0x20020021020020, 0x800800021820021, 0x800840800000000, 0x861840840800800, 0x21020020021000, 0x21021000020020, 0x800800840020820, 0x840840800800840, 0x20000821800, 0x20020021020000, 0x800021820, 0x840800800]
def trace_6666000000000000_5 : List Nat := trace_6666000000000000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_6666000000000000_5 : LowU true 0x6666000000000000 target 5 :=
  prove_lowU_T true true 0x6666000000000000 target 0x2664000000000000 [49, 62] [0x2000000000000, 0x4000000000000000] [] [] 4 trace_6666000000000000_5
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_6666660000000000_6 : LowU true 0x6666660000000000 target 6 :=
  prove_lowU true true 0x6666660000000000 target 0x2664240000000000 [41, 46, 49, 62] [0x6666000000000000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666000000000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7777770000000000_6 : LowU true 0x7777770000000000 target 6 :=
  prove_lowU true false 0x7777770000000000 target 0x5113530000000000 [42, 45, 50, 53, 54, 57, 58, 61] [0x6666660000000000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666660000000000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_6666000044440000_6 : LowU true 0x6666000044440000 target 6 :=
  prove_lowU true true 0x6666000044440000 target 0x2664000000400000 [18, 26, 30, 49, 62] [0x6666000000000000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666000000000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7777000044440000_6 : LowU true 0x7777000044440000 target 6 :=
  prove_lowU true false 0x7777000044440000 target 0x5113000044040000 [22, 50, 53, 54, 57, 58, 61] [0x6666000044440000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666000044440000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_77000000440000_4 : LowU true 0x77000000440000 target 4 :=
  prove_lowU true false 0x77000000440000 target 0x13000000040000 [22, 50, 53, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_707070004040400_4 : LowU true 0x707070004040400 target 4 :=
  prove_lowU true false 0x707070004040400 target 0x103030004040400 [42, 50, 57, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7070700040404000_4 : LowU true 0x7070700040404000 target 4 :=
  prove_lowU true false 0x7070700040404000 target 0x5010500040000000 [14, 22, 45, 53, 54, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222220000000000_2 : LowU true 0x2222220000000000 target 2 :=
  prove_lowU true true 0x2222220000000000 target 0x2220200000000000 [41, 49] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
