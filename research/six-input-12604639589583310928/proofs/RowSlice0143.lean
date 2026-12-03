import RowSlice0142

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4808080c4808080_4 : LowU true 0xc4808080c4808080 target 4 :=
  prove_lowU true true 0xc4808080c4808080 target 0x8480808080800000 [7, 15, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4488008844880088_4 : LowU true 0x4488008844880088 target 4 :=
  prove_lowU true false 0x4488008844880088 target 0x4000000044080088 [23, 35, 39, 51, 55, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cc888888cc888888_6_0 : List Nat := [0x200020c0800041, 0x8408808008000a1, 0x600010419c0208, 0x41800220008840, 0x9002a4002900081, 0x800041043900246, 0x900143120003080, 0x1c2060001040005, 0xc0003041045082, 0x2052270059c0800, 0x148800221001288, 0x200038800c1041, 0x9e1001085246167, 0x79e0007220021, 0x410459e0021220, 0xc70e2003083102, 0x9000039c0843800, 0x142285085081041, 0x2468401491850c2, 0x21c2900083800, 0xc58808001400a4, 0x1472471c2103800, 0x246166900285246, 0x147900]
def trace_cc888888cc888888_6 : List Nat := trace_cc888888cc888888_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc888888cc888888_6 : LowU true 0xcc888888cc888888 target 6 :=
  prove_lowU_T true true 0xcc888888cc888888 target 0x8c88888888800000 [3, 7, 11, 15, 19, 26, 30, 62] [0x8, 0x80, 0x800, 0x8000, 0x80000, 0x4000000, 0x40000000, 0x4000000000000000] [0x44000000cc888888, 0xcc008800cc008800, 0xcc880000cc880000, 0xcc880088cc880088, 0x88008800880088, 0x4c0808084c080808, 0xc0808080c080808, 0xcc888888, 0xc4808080c4808080, 0x4488008844880088] [5, 4, 4, 5, 2, 4, 3, 3, 4, 4] 5 trace_cc888888cc888888_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44000000cc888888_5⟩, ⟨⟨by decide, by decide, by decide, f_cc008800cc008800_4⟩, ⟨⟨by decide, by decide, by decide, f_cc880000cc880000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc880088cc880088_5⟩, ⟨⟨by decide, by decide, by decide, f_88008800880088_2⟩, ⟨⟨by decide, by decide, by decide, f_4c0808084c080808_4⟩, ⟨⟨by decide, by decide, by decide, f_c0808080c080808_3⟩, ⟨⟨by decide, by decide, by decide, f_cc888888_3⟩, ⟨⟨by decide, by decide, by decide, f_c4808080c4808080_4⟩, ⟨⟨by decide, by decide, by decide, f_4488008844880088_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444000000440000_3 : LowU true 0x4444000000440000 target 3 :=
  prove_lowU true true 0x4444000000440000 target 0x444000000400000 [18, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_808c8c80808_5 : LowU true 0x808c8c80808 target 5 :=
  prove_lowU true true 0x808c8c80808 target 0x80888c00000 [3, 11, 19, 30] [0xc8c80000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8c80000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c80808c8c80808_5 : LowU true 0xc8c80808c8c80808 target 5 :=
  prove_lowU true true 0xc8c80808c8c80808 target 0x88c8080888c00000 [3, 11, 19, 30, 62] [0x808c8c80808] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_808c8c80808_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4008000c4008000_4 : LowU true 0xc4008000c4008000 target 4 :=
  prove_lowU true false 0xc4008000c4008000 target 0x4000000044008000 [31, 47, 58, 63] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
