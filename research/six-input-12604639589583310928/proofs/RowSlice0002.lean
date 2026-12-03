import RowSlice0001

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0c000_4 : LowU true 0xc0c0c000 target 4 :=
  prove_lowU true true 0xc0c0c000 target 0x80c04000 [15, 30] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc44cc00_5 : LowU true 0xcc44cc00 target 5 :=
  prove_lowU true false 0xcc44cc00 target 0x44048c00 [14, 22, 27, 31] [0xcc00cc00] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc88cc00_5 : LowU true 0xcc88cc00 target 5 :=
  prove_lowU true false 0xcc88cc00 target 0x44088c00 [14, 23, 27, 31] [0xcc00cc00] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c8c800_5 : LowU true 0xc8c8c800 target 5 :=
  prove_lowU true true 0xc8c8c800 target 0x88c04000 [11, 15, 19, 30] [0xc0c0c000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4c4c400_5 : LowU true 0xc4c4c400 target 5 :=
  prove_lowU true false 0xc4c4c400 target 0x44048400 [14, 22, 23, 31] [0xc0c0c000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000cc00_4 : LowU true 0xc000cc00 target 4 :=
  prove_lowU true false 0xc000cc00 target 0x40008c00 [14, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0cc00_5 : LowU true 0xc0c0cc00 target 5 :=
  prove_lowU true false 0xc0c0cc00 target 0x40008c00 [14, 22, 23, 31] [0xc000cc00] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000cc00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888cc00_4 : LowU true 0x8888cc00 target 4 :=
  prove_lowU true false 0x8888cc00 target 0x88c00 [14, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc4400_4 : LowU true 0xcccc4400 target 4 :=
  prove_lowU true false 0xcccc4400 target 0x440c0400 [14, 22, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc8800_4 : LowU true 0xcccc8800 target 4 :=
  prove_lowU true false 0xcccc8800 target 0x440c8800 [22, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c4c00_4 : LowU true 0x4c4c4c00 target 4 :=
  prove_lowU true false 0x4c4c4c00 target 0x440c0c00 [14, 22, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444cc00_3 : LowU true 0x4444cc00 target 3 :=
  prove_lowU true false 0x4444cc00 target 0x44048c00 [14, 22] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cccccc00_6_0 : List Nat := [0xa0412410c0880, 0xcb0630010402a0, 0x1c42042c30c32cf, 0x412ca2a2004204, 0x8801020410408c0, 0x2002302000e800, 0x8008e38800442e3, 0x10810b863840860, 0x8003410490430c7, 0x420412cb280820, 0x204183143183143, 0x2cc2a20042041c4, 0x204183143042041, 0x1c4]
def trace_cccccc00_6 : List Nat := trace_cccccc00_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccccc00_6 : LowU true 0xcccccc00 target 6 :=
  prove_lowU_T true false 0xcccccc00 target 0x440c8c00 [14, 22, 23, 27, 31] [0x4000, 0x400000, 0x800000, 0x8000000, 0x80000000] [0xc0ccc000, 0xcc0ccc00, 0xcc00cc00, 0xc0c0c000, 0xcc44cc00, 0xcc88cc00, 0xc8c8c800, 0xc4c4c400, 0xc0c0cc00, 0xcccc0000, 0x8888cc00, 0xcccc4400, 0xcccc8800, 0x4c4c4c00, 0x4444cc00] [5, 5, 4, 4, 5, 5, 5, 5, 5, 3, 4, 4, 4, 4, 3] 5 trace_cccccc00_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0ccc000_5⟩, ⟨⟨by decide, by decide, by decide, f_cc0ccc00_5⟩, ⟨⟨by decide, by decide, by decide, f_cc00cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc44cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_cc88cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_c8c8c800_5⟩, ⟨⟨by decide, by decide, by decide, f_c4c4c400_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c0cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_8888cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_cccc4400_4⟩, ⟨⟨by decide, by decide, by decide, f_cccc8800_4⟩, ⟨⟨by decide, by decide, by decide, f_4c4c4c00_4⟩, ⟨⟨by decide, by decide, by decide, f_4444cc00_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44008888cc00_6 : LowU true 0x44008888cc00 target 6 :=
  prove_lowU true false 0x44008888cc00 target 0x400000088c00 [14, 23, 27, 31, 42] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444440044444400_5 : LowU true 0x4444440044444400 target 5 :=
  prove_lowU true false 0x4444440044444400 target 0x4000400044040400 [14, 22, 42, 50, 54, 58] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44004400c000c000_5 : LowU true 0x44004400c000c000 target 5 :=
  prove_lowU true false 0x44004400c000c000 target 0x4000400040008000 [14, 31, 42, 58] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44444400c0c0c000_6 : LowU true 0x44444400c0c0c000 target 6 :=
  prove_lowU true true 0x44444400c0c0c000 target 0x444040080c04000 [15, 30, 46, 62] [0x44004400c000c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44004400c000c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40444000c0ccc000_6 : LowU true 0x40444000c0ccc000 target 6 :=
  prove_lowU true false 0x40444000c0ccc000 target 0x40004000400c8000 [14, 22, 23, 31, 50, 54] [0xc0ccc000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0ccc000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4040440040404400_5 : LowU true 0x4040440040404400 target 5 :=
  prove_lowU true false 0x4040440040404400 target 0x4000400040000400 [14, 22, 42, 54] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40404400c0c0cc00_6 : LowU true 0x40404400c0c0cc00 target 6 :=
  prove_lowU true false 0x40404400c0c0cc00 target 0x4000400040008c00 [14, 22, 23, 31, 42, 54] [0x4040440040404400] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4040440040404400_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
