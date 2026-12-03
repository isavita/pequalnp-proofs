import RowSlice0228

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffaaff0000000000_5 : LowU true 0xffaaff0000000000 target 5 :=
  prove_lowU true true 0xffaaff0000000000 target 0xaea8ac0000000000 [40, 41, 44, 46, 49, 56, 60, 62] [0xff0000000000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff0000000000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffaaffaa00000000_5 : LowU true 0xffaaffaa00000000 target 5 :=
  prove_lowU true true 0xffaaffaa00000000 target 0xaea8aca800000000 [33, 40, 41, 44, 46, 49, 56, 60, 62] [0xffaaff0000000000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffaaff0000000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2222772200000000_5 : LowU true 0x2222772200000000 target 5 :=
  prove_lowU true false 0x2222772200000000 target 0x2530200000000 [37, 42, 45, 53, 57, 61] [0x2222770000000000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2222770000000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7722772200000000_5 : LowU true 0x7722772200000000 target 5 :=
  prove_lowU true false 0x7722772200000000 target 0x5102530200000000 [37, 42, 45, 53, 57, 58, 61] [0x2222772200000000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_2222772200000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3322332200000000_3 : LowU true 0x3322332200000000 target 3 :=
  prove_lowU true false 0x3322332200000000 target 0x1102130200000000 [37, 45, 53, 57, 61] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_dd88000000880000_4 : LowU true 0xdd88000000880000 target 4 :=
  prove_lowU true true 0xdd88000000880000 target 0x8c88000000800000 [19, 56, 60, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_dd88dd8800880088_5 : LowU true 0xdd88dd8800880088 target 5 :=
  prove_lowU true true 0xdd88dd8800880088 target 0x8c888c8800800000 [3, 7, 19, 40, 44, 46, 56, 60, 62] [0xdd88000000880000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_dd88000000880000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc88cc8800880088_4 : LowU true 0xcc88cc8800880088 target 4 :=
  prove_lowU true true 0xcc88cc8800880088 target 0x8c888c8800800000 [3, 7, 19, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_ffaaffaa00880088_7_0 : List Nat := [0x881800060060001, 0x600600010c1800, 0xc4001840841800, 0x8008008c0840103, 0x8001458801c5147, 0xc40c40e4026003, 0x9800c20820c2082, 0x8001458401c5147, 0x820c10e4027003, 0xc31000020820c2, 0x258e30218a1004, 0xa210218e00258a0, 0x5a230058e3007, 0x8200258a20078e1, 0x1258200218a0021, 0x43043082083103, 0x1e3023007022001, 0xc39000c50c40c4, 0x7800800800840, 0x230050230058e3, 0x820870820c2168, 0x800840800840800, 0x238610078e2005, 0x820022860022820, 0xc31030420820e3, 0x258e30218a1004, 0xa210218e00258a0, 0x5a230058e3007, 0x9000e69800c78e1, 0x820831031030e9, 0x220030e6003, 0x8008008801030c4, 0x800800940840800, 0xc40c40e4026003, 0x1410419800c40c4, 0x9809800c31e4003, 0x1031078c08c01c3, 0x9800c31a4003143, 0x8c01638c01c3980, 0x8c0161001800040, 0x821c2083085a00, 0x50e40290030c2, 0x9000e99c00c78e2, 0x20820c30e6]
def trace_ffaaffaa00880088_7 : List Nat := trace_ffaaffaa00880088_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffaaffaa00880088_7 : LowU true 0xffaaffaa00880088 target 7 :=
  prove_lowU_T true true 0xffaaffaa00880088 target 0xaea8aca800800000 [3, 7, 19, 33, 40, 41, 44, 46, 49, 56, 60, 62] [0x8, 0x80, 0x80000, 0x200000000, 0x10000000000, 0x20000000000, 0x100000000000, 0x400000000000, 0x2000000000000, 0x100000000000000, 0x1000000000000000, 0x4000000000000000] [0xffaaffaa00000000, 0x7722772200000000, 0xaa00aa00880088, 0xff00ff0000000000, 0x3322332200000000, 0xdd88dd8800880088, 0xcc88cc8800880088] [5, 5, 4, 4, 3, 5, 4] 6 trace_ffaaffaa00880088_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffaaffaa00000000_5⟩, ⟨⟨by decide, by decide, by decide, f_7722772200000000_5⟩, ⟨⟨by decide, by decide, by decide, f_aa00aa00880088_4⟩, ⟨⟨by decide, by decide, by decide, f_ff00ff0000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_3322332200000000_3⟩, ⟨⟨by decide, by decide, by decide, f_dd88dd8800880088_5⟩, ⟨⟨by decide, by decide, by decide, f_cc88cc8800880088_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffccff0000000000_5 : LowU true 0xffccff0000000000 target 5 :=
  prove_lowU true true 0xffccff0000000000 target 0xaeccac0000000000 [40, 41, 44, 46, 56, 60, 62] [0xff0000000000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff0000000000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffccffcc00000000_5 : LowU true 0xffccffcc00000000 target 5 :=
  prove_lowU true true 0xffccffcc00000000 target 0xaeccaccc00000000 [40, 41, 44, 46, 56, 60, 62] [0xffccff0000000000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffccff0000000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7744774400000000_5 : LowU true 0x7744774400000000 target 5 :=
  prove_lowU true true 0x7744774400000000 target 0x2644244400000000 [40, 41, 44, 46, 56, 60, 62] [0x774400000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_774400000000_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
