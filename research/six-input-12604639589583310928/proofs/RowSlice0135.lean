import RowSlice0134

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff33000000000000_4 : LowU true 0xff33000000000000 target 4 :=
  prove_lowU true false 0xff33000000000000 target 0x5113000000000000 [53, 57, 58, 59, 61, 63] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000cc_2 : LowU true 0xcc000000cc target 2 :=
  prove_lowU true true 0xcc000000cc target 0xcc00000040 [2, 3, 7] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3300cc00000000_2 : LowU true 0x3300cc00000000 target 2 :=
  prove_lowU true true 0x3300cc00000000 target 0x2000cc00000000 [48, 49, 52] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_3300cc000000cc_5_0 : List Nat := [0x218200240e2001, 0xe10248200210e1, 0x210e1021820022, 0xa0023963022820, 0x230a0021961021, 0x9610210a0022962, 0x258200220a0021, 0x8008408008c0020, 0x940800840800900, 0x840025020820020, 0x800840800940800, 0x258008008c0]
def trace_3300cc000000cc_5 : List Nat := trace_3300cc000000cc_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3300cc000000cc_5 : LowU true 0x3300cc000000cc target 5 :=
  prove_lowU_T true false 0x3300cc000000cc target 0x1300000000008c [6, 34, 35, 38, 39, 53] [0x40, 0x400000000, 0x800000000, 0x4000000000, 0x8000000000, 0x20000000000000] [0x330000000000cc, 0xcc000000cc, 0x3300cc00000000] [4, 2, 2] 4 trace_3300cc000000cc_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_330000000000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cc_2⟩, ⟨⟨by decide, by decide, by decide, f_3300cc00000000_2⟩, True.intro⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00cc000000cc_5 : LowU true 0xff00cc000000cc target 5 :=
  prove_lowU true true 0xff00cc000000cc target 0xec00cc00000040 [2, 3, 7, 48, 49, 52] [0x3300cc000000cc] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3300cc000000cc_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3333000000000000_2 : LowU true 0x3333000000000000 target 2 :=
  prove_lowU true false 0x3333000000000000 target 0x1113000000000000 [53, 57, 61] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555004400000044_4 : LowU true 0x5555004400000044 target 4 :=
  prove_lowU true false 0x5555004400000044 target 0x5111000000000004 [6, 34, 38, 50, 54, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f000c0000000c0_4 : LowU true 0xf0f000c0000000c0 target 4 :=
  prove_lowU true true 0xf0f000c0000000c0 target 0xa0e000c000000040 [7, 52, 60, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5544004400000044_4 : LowU true 0x5544004400000044 target 4 :=
  prove_lowU true true 0x5544004400000044 target 0x444004400000040 [2, 56, 60, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffcc00cc000000cc_5 : LowU true 0xffcc00cc000000cc target 5 :=
  prove_lowU true true 0xffcc00cc000000cc target 0xaecc00cc00000040 [2, 3, 7, 56, 60, 62] [0x5544004400000044] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5544004400000044_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc00cc000000cc_4 : LowU true 0xcccc00cc000000cc target 4 :=
  prove_lowU true true 0xcccc00cc000000cc target 0x8ccc00cc00000040 [2, 3, 7, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f000c0000000c_3 : LowU true 0xf0f000c0000000c target 3 :=
  prove_lowU true true 0xf0f000c0000000c target 0xe0c000c00000000 [2, 3, 48, 49, 56] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaa008800000088_3 : LowU true 0xaaaa008800000088 target 3 :=
  prove_lowU true true 0xaaaa008800000088 target 0xaaa8008800000000 [3, 7, 49] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
