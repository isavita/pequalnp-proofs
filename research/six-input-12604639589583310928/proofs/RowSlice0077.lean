import RowSlice0076

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_444488880000_5_0 : List Nat := [0x20020000861840, 0x20021020021, 0x21020021021021, 0x20021020021020, 0x840800800020820, 0x840800800800840, 0x840800800800840, 0x821800800840800, 0x20020021000, 0x20021020000020, 0x21020021020020, 0x840800021820020, 0x800840800840800, 0x800840000800000, 0x861840800800, 0x20021020021020, 0x21021021000020, 0x20820021020020, 0x800840840800800, 0x800800840800800, 0x821800840840, 0x20000020021, 0x20020021020020, 0x800800021820021, 0x800840800000000, 0x861840840800800, 0x21020020021000, 0x21021000020020, 0x800800840020820, 0x840840800800840, 0x20000821800, 0x20020021020000, 0x800021820, 0x840800800]
def trace_444488880000_5 : List Nat := trace_444488880000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444488880000_5 : LowU true 0x444488880000 target 5 :=
  prove_lowU_T true true 0x444488880000 target 0x44488800000 [19, 46] [0x80000, 0x400000000000] [] [] 4 trace_444488880000_5
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444c0c04040_4 : LowU true 0x4444c0c04040 target 4 :=
  prove_lowU true true 0x4444c0c04040 target 0x44480c04040 [30, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44440c0c0404_4 : LowU true 0x44440c0c0404 target 4 :=
  prove_lowU true false 0x44440c0c0404 target 0x4000040c0404 [27, 34, 38, 42] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404cccc0404_4 : LowU true 0x404cccc0404 target 4 :=
  prove_lowU true false 0x404cccc0404 target 0x440c0404 [22, 23, 27, 31, 34, 42] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_4444cccc4444_7_0 : List Nat := [0x1e200708408238d, 0x20110104e2471e4, 0x44041000008800, 0x14329128b29028b, 0x1c20a50e5002183, 0x2c110104a1c81c7, 0xc50cb38b2ca40a, 0x208283980041046, 0x9a6980044041248, 0x40824a20724c1c0, 0xca3ca283123003, 0x8002a02a00060c5, 0x28920e1c91c0826, 0xca2831250033c8, 0x1831432c60c5]
def trace_4444cccc4444_7 : List Nat := trace_4444cccc4444_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444cccc4444_7 : LowU true 0x4444cccc4444 target 7 :=
  prove_lowU_T true true 0x4444cccc4444 target 0x44488c04040 [2, 10, 18, 19, 26, 30, 46] [0x4, 0x400, 0x40000, 0x80000, 0x4000000, 0x40000000, 0x400000000000] [0x4400cccc4400, 0x4400cc884400, 0x4400cc004400, 0x4444cc004400, 0x4404cc0c4404, 0x4440ccc04440, 0x444444444444, 0x444400004444, 0x4444c0c04444, 0xcccc0000, 0x4040cccc4040, 0x4040c8c84040, 0x444488884444, 0x444488880000, 0x4444c0c04040, 0x44440c0c0404, 0x404cccc0404] [6, 6, 5, 6, 6, 6, 5, 4, 6, 3, 5, 5, 5, 5, 4, 4, 4] 6 trace_4444cccc4444_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400cccc4400_6⟩, ⟨⟨by decide, by decide, by decide, f_4400cc884400_6⟩, ⟨⟨by decide, by decide, by decide, f_4400cc004400_5⟩, ⟨⟨by decide, by decide, by decide, f_4444cc004400_6⟩, ⟨⟨by decide, by decide, by decide, f_4404cc0c4404_6⟩, ⟨⟨by decide, by decide, by decide, f_4440ccc04440_6⟩, ⟨⟨by decide, by decide, by decide, f_444444444444_5⟩, ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, ⟨⟨by decide, by decide, by decide, f_4444c0c04444_6⟩, ⟨⟨by decide, by decide, by decide, f_cccc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_4040cccc4040_5⟩, ⟨⟨by decide, by decide, by decide, f_4040c8c84040_5⟩, ⟨⟨by decide, by decide, by decide, f_444488884444_5⟩, ⟨⟨by decide, by decide, by decide, f_444488880000_5⟩, ⟨⟨by decide, by decide, by decide, f_4444c0c04040_4⟩, ⟨⟨by decide, by decide, by decide, f_44440c0c0404_4⟩, ⟨⟨by decide, by decide, by decide, f_404cccc0404_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444000044cc_5 : LowU true 0x4444000044cc target 5 :=
  prove_lowU true false 0x4444000044cc target 0x40000000048c [6, 14, 34, 38, 42] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44440000cccc_5 : LowU true 0x44440000cccc target 5 :=
  prove_lowU true false 0x44440000cccc target 0x400000008c8c [6, 14, 34, 38, 42] [0x4444000044cc] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000044cc_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c00000c0cc_5 : LowU true 0xc0c00000c0cc target 5 :=
  prove_lowU true false 0xc0c00000c0cc target 0x40000000808c [6, 14, 38, 39, 47] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c00000cccc_5 : LowU true 0xc0c00000cccc target 5 :=
  prove_lowU true false 0xc0c00000cccc target 0x400000008c8c [6, 14, 38, 39, 47] [0xc0c00000c0cc] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0cc_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
