import RowSlice0080

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_808c8c80808c8c8_6_0 : List Nat := [0x2c920096594024a, 0x309104900103041, 0x1422c4107103041, 0x820800042042082, 0x1041c40c104c240, 0x4120904104000a, 0x82000082085081, 0x821422c20a5002, 0xa040900042042, 0x4104c301280320, 0x821422c4107108, 0x28000234b082142, 0x82000604104c309, 0x965940360960025, 0x1421041c408218c, 0x107103041041082, 0x420420821422c4]
def trace_808c8c80808c8c8_6 : List Nat := trace_808c8c80808c8c8_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_808c8c80808c8c8_6 : LowU true 0x808c8c80808c8c8 target 6 :=
  prove_lowU_T true true 0x808c8c80808c8c8 target 0x80888c808004040 [3, 7, 11, 15, 19, 46] [0x8, 0x80, 0x800, 0x8000, 0x80000, 0x400000000000] [0xc0c00000c0c0, 0x808c8000808c800, 0xc0c00808c8c8, 0x808c8c80800c800, 0x800c8400800c840, 0x800c8000800c800, 0x800c8000808c8c8, 0x808080808080808, 0x40400808c8c8, 0x808c8c808080808, 0x808404008084040, 0x808c8c808080000, 0x80800000808c8c8] [4, 5, 5, 5, 5, 4, 5, 2, 4, 4, 4, 3, 3] 5 trace_808c8c80808c8c8_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_808c8000808c800_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c00808c8c8_5⟩, ⟨⟨by decide, by decide, by decide, f_808c8c80800c800_5⟩, ⟨⟨by decide, by decide, by decide, f_800c8400800c840_5⟩, ⟨⟨by decide, by decide, by decide, f_800c8000800c800_4⟩, ⟨⟨by decide, by decide, by decide, f_800c8000808c8c8_5⟩, ⟨⟨by decide, by decide, by decide, f_808080808080808_2⟩, ⟨⟨by decide, by decide, by decide, f_40400808c8c8_4⟩, ⟨⟨by decide, by decide, by decide, f_808c8c808080808_4⟩, ⟨⟨by decide, by decide, by decide, f_808404008084040_4⟩, ⟨⟨by decide, by decide, by decide, f_808c8c808080000_3⟩, ⟨⟨by decide, by decide, by decide, f_80800000808c8c8_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_88880000c8c84040_5 : LowU true 0x88880000c8c84040 target 5 :=
  prove_lowU true true 0x88880000c8c84040 target 0x8888000088c04040 [19, 30] [0xc8c84040] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8c84040_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8004000c8c84040_5 : LowU true 0xc8004000c8c84040 target 5 :=
  prove_lowU true true 0xc8004000c8c84040 target 0x8800000088c04040 [19, 30, 46, 62] [0xc8c84040] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8c84040_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8080000c8c84040_5 : LowU true 0x8080000c8c84040 target 5 :=
  prove_lowU true true 0x8080000c8c84040 target 0x808000088c04040 [19, 30] [0xc8c84040] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8c84040_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c80040c8c84040_5 : LowU true 0xc80040c8c84040 target 5 :=
  prove_lowU true true 0xc80040c8c84040 target 0xc8004088c04040 [19, 30] [0xc8c84040] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8c84040_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888000088880000_2 : LowU true 0x8888000088880000 target 2 :=
  prove_lowU true true 0x8888000088880000 target 0x8888000088800000 [19] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8880000c8880000_3 : LowU true 0xc8880000c8880000 target 3 :=
  prove_lowU true true 0xc8880000c8880000 target 0x8888000088800000 [19, 30, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_888000008880000_2 : LowU true 0x888000008880000 target 2 :=
  prove_lowU true true 0x888000008880000 target 0x888000008800000 [19] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8084000c8084000_4 : LowU true 0xc8084000c8084000 target 4 :=
  prove_lowU true true 0xc8084000c8084000 target 0x8808000088004000 [19, 30, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0884000c0884000_4 : LowU true 0xc0884000c0884000 target 4 :=
  prove_lowU true true 0xc0884000c0884000 target 0x8088000080804000 [19, 30, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8884000c8884000_5 : LowU true 0xc8884000c8884000 target 5 :=
  prove_lowU true true 0xc8884000c8884000 target 0x8888000088804000 [19, 30, 46, 62] [0x8888000088880000, 0xc8880000c8880000, 0x888000008880000, 0xc8084000c8084000, 0xc0884000c0884000] [2, 3, 2, 4, 4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_8888000088880000_2⟩, ⟨⟨by decide, by decide, by decide, f_c8880000c8880000_3⟩, ⟨⟨by decide, by decide, by decide, f_888000008880000_2⟩, ⟨⟨by decide, by decide, by decide, f_c8084000c8084000_4⟩, ⟨⟨by decide, by decide, by decide, f_c0884000c0884000_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c8404088880000_4 : LowU true 0xc8c8404088880000 target 4 :=
  prove_lowU true true 0xc8c8404088880000 target 0x88c8004088800000 [19, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40c8404040c84040_4 : LowU true 0x40c8404040c84040 target 4 :=
  prove_lowU true true 0x40c8404040c84040 target 0xc8004000c04040 [19, 30, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888404088884040_4 : LowU true 0x8888404088884040 target 4 :=
  prove_lowU true true 0x8888404088884040 target 0x8888004088804040 [19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8004040c8004040_3 : LowU true 0xc8004040c8004040 target 3 :=
  prove_lowU true true 0xc8004040c8004040 target 0x8800004088004040 [30, 46, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_c8c84040c8c84040_6_0 : List Nat := [0x41086084041043, 0x1e2007041043045, 0x8004021c2080000, 0x80042100c800800, 0x20924d24d2e0010, 0x24d2e00101c1041, 0x4114000f40924d, 0x34e20820a1c71c1, 0x38f24720e24d840, 0x60001040840, 0x1cb1c71c1041000, 0x8002c924a2471ca, 0x2e082000a248289, 0x20924d24d]
def trace_c8c84040c8c84040_6 : List Nat := trace_c8c84040c8c84040_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c84040c8c84040_6 : LowU true 0xc8c84040c8c84040 target 6 :=
  prove_lowU_T true true 0xc8c84040c8c84040 target 0x88c8004088c04040 [19, 30, 46, 62] [0x80000, 0x40000000, 0x400000000000, 0x4000000000000000] [0x4040c8c84040, 0xc8c84040, 0x88880000c8c84040, 0xc8004000c8c84040, 0x8080000c8c84040, 0xc80040c8c84040, 0xc8c80000c8c80000, 0x4848404048484040, 0xc8884000c8884000, 0x4040404040404040, 0xc8084000c8084000, 0xc8c8404088880000, 0x40c8404040c84040, 0x8888404088884040, 0x808404008084040, 0xc8004040c8004040] [5, 4, 5, 5, 5, 5, 4, 5, 5, 2, 4, 4, 4, 4, 4, 3] 5 trace_c8c84040c8c84040_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4040c8c84040_5⟩, ⟨⟨by decide, by decide, by decide, f_c8c84040_4⟩, ⟨⟨by decide, by decide, by decide, f_88880000c8c84040_5⟩, ⟨⟨by decide, by decide, by decide, f_c8004000c8c84040_5⟩, ⟨⟨by decide, by decide, by decide, f_8080000c8c84040_5⟩, ⟨⟨by decide, by decide, by decide, f_c80040c8c84040_5⟩, ⟨⟨by decide, by decide, by decide, f_c8c80000c8c80000_4⟩, ⟨⟨by decide, by decide, by decide, f_4848404048484040_5⟩, ⟨⟨by decide, by decide, by decide, f_c8884000c8884000_5⟩, ⟨⟨by decide, by decide, by decide, f_4040404040404040_2⟩, ⟨⟨by decide, by decide, by decide, f_c8084000c8084000_4⟩, ⟨⟨by decide, by decide, by decide, f_c8c8404088880000_4⟩, ⟨⟨by decide, by decide, by decide, f_40c8404040c84040_4⟩, ⟨⟨by decide, by decide, by decide, f_8888404088884040_4⟩, ⟨⟨by decide, by decide, by decide, f_808404008084040_4⟩, ⟨⟨by decide, by decide, by decide, f_c8004040c8004040_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
