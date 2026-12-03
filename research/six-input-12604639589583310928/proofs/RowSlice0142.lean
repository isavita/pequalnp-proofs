import RowSlice0141

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc008800cc008800_4 : LowU true 0xcc008800cc008800 target 4 :=
  prove_lowU true true 0xcc008800cc008800 target 0x8c00880088000000 [11, 15, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0088000c000800_4 : LowU true 0xcc0088000c000800 target 4 :=
  prove_lowU true true 0xcc0088000c000800 target 0x8c00880008000000 [11, 26, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc4488000c040800_5 : LowU true 0xcc4488000c040800 target 5 :=
  prove_lowU true true 0xcc4488000c040800 target 0x8c44880008000000 [11, 18, 26, 62] [0xcc0088000c000800] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc0088000c000800_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0448000c0448000_4 : LowU true 0xc0448000c0448000 target 4 :=
  prove_lowU true true 0xc0448000c0448000 target 0x8044800080400000 [15, 18, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_440000cc448800_4 : LowU true 0x440000cc448800 target 4 :=
  prove_lowU true false 0x440000cc448800 target 0x44048800 [22, 27, 31, 50, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800cc448800_4 : LowU true 0x8800cc448800 target 4 :=
  prove_lowU true false 0x8800cc448800 target 0x44048800 [22, 27, 31, 43, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0408000cc448800_4 : LowU true 0xc0408000cc448800 target 4 :=
  prove_lowU true false 0xc0408000cc448800 target 0x4000000044048800 [22, 27, 31, 47, 54, 63] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc44880088008800_4 : LowU true 0xcc44880088008800 target 4 :=
  prove_lowU true true 0xcc44880088008800 target 0x8c44880088000000 [11, 15, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0408000c0408000_3 : LowU true 0xc0408000c0408000 target 3 :=
  prove_lowU true true 0xc0408000c0408000 target 0x8040800080400000 [15, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc448800_3 : LowU true 0xcc448800 target 3 :=
  prove_lowU true false 0xcc448800 target 0x44048800 [22, 27, 31] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc44880000440000_4 : LowU true 0xcc44880000440000 target 4 :=
  prove_lowU true true 0xcc44880000440000 target 0x8c44880000400000 [18, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444880044448800_4 : LowU true 0x4444880044448800 target 4 :=
  prove_lowU true false 0x4444880044448800 target 0x4000000044048800 [22, 43, 47, 50, 54, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cc448800cc448800_6_0 : List Nat := [0x18f286040800081, 0x1820412a10071c7, 0x4128b1c71c63c9, 0x43880206880182, 0x1c718f246041101, 0x8c000008104c2c7, 0x8408ce8003c98e5, 0x825800822800365, 0x440410c6041148, 0x1a2006403044046, 0xc11018401c71c0, 0x1840410c40410c6, 0x40410c11a2008]
def trace_cc448800cc448800_6 : List Nat := trace_cc448800cc448800_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc448800cc448800_6 : LowU true 0xcc448800cc448800 target 6 :=
  prove_lowU_T true true 0xcc448800cc448800 target 0x8c44880088400000 [11, 15, 18, 26, 30, 62] [0x800, 0x8000, 0x40000, 0x4000000, 0x40000000, 0x4000000000000000] [0x4444000044440000, 0x44440000cc448800, 0xc4448000c4448000, 0x4c4408004c440800, 0xcc440000cc440000, 0xcc008800cc008800, 0xcc4488000c040800, 0xc0448000c0448000, 0x440000cc448800, 0x8800cc448800, 0xc0408000cc448800, 0xcc44880088008800, 0xc0408000c0408000, 0xcc448800, 0xcc44880000440000, 0x4444880044448800] [3, 5, 5, 5, 4, 4, 5, 4, 4, 4, 4, 4, 3, 3, 4, 4] 5 trace_cc448800cc448800_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000044440000_3⟩, ⟨⟨by decide, by decide, by decide, f_44440000cc448800_5⟩, ⟨⟨by decide, by decide, by decide, f_c4448000c4448000_5⟩, ⟨⟨by decide, by decide, by decide, f_4c4408004c440800_5⟩, ⟨⟨by decide, by decide, by decide, f_cc440000cc440000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc008800cc008800_4⟩, ⟨⟨by decide, by decide, by decide, f_cc4488000c040800_5⟩, ⟨⟨by decide, by decide, by decide, f_c0448000c0448000_4⟩, ⟨⟨by decide, by decide, by decide, f_440000cc448800_4⟩, ⟨⟨by decide, by decide, by decide, f_8800cc448800_4⟩, ⟨⟨by decide, by decide, by decide, f_c0408000cc448800_4⟩, ⟨⟨by decide, by decide, by decide, f_cc44880088008800_4⟩, ⟨⟨by decide, by decide, by decide, f_c0408000c0408000_3⟩, ⟨⟨by decide, by decide, by decide, f_cc448800_3⟩, ⟨⟨by decide, by decide, by decide, f_cc44880000440000_4⟩, ⟨⟨by decide, by decide, by decide, f_4444880044448800_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44000000cc888888_5 : LowU true 0x44000000cc888888 target 5 :=
  prove_lowU true false 0x44000000cc888888 target 0x4000000044088888 [23, 27, 31, 58] [0x44000000cc880000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44000000cc880000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc880000cc880000_4 : LowU true 0xcc880000cc880000 target 4 :=
  prove_lowU true true 0xcc880000cc880000 target 0x8c88000088800000 [19, 26, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc880088cc880088_5 : LowU true 0xcc880088cc880088 target 5 :=
  prove_lowU true true 0xcc880088cc880088 target 0x8c88008888800000 [3, 7, 19, 26, 30, 62] [0x44000000cc880088] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44000000cc880088_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_88008800880088_2 : LowU true 0x88008800880088 target 2 :=
  prove_lowU true true 0x88008800880088 target 0x88008800800000 [3, 7, 19] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c0808084c080808_4 : LowU true 0x4c0808084c080808 target 4 :=
  prove_lowU true false 0x4c0808084c080808 target 0x4000000044080808 [27, 35, 43, 51, 58, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0808080c080808_3 : LowU true 0xc0808080c080808 target 3 :=
  prove_lowU true true 0xc0808080c080808 target 0xc08080808000000 [3, 11, 19, 26] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc888888_3 : LowU true 0xcc888888 target 3 :=
  prove_lowU true false 0xcc888888 target 0x44088888 [23, 27, 31] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
