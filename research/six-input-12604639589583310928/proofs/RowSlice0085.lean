import RowSlice0084

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc08cc08_5 : LowU true 0xcc08cc08 target 5 :=
  prove_lowU true false 0xcc08cc08 target 0x44088c08 [14, 27, 31] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc884400_4 : LowU true 0xcc884400 target 4 :=
  prove_lowU true false 0xcc884400 target 0x44080400 [14, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c084c08_4 : LowU true 0x4c084c08 target 4 :=
  prove_lowU true false 0x4c084c08 target 0x44080c08 [14, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888cc88_4 : LowU true 0x8888cc88 target 4 :=
  prove_lowU true false 0x8888cc88 target 0x88c88 [14, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c08cc88_4 : LowU true 0xc08cc88 target 4 :=
  prove_lowU true false 0xc08cc88 target 0x4088c88 [14, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44884488_4 : LowU true 0x44884488 target 4 :=
  prove_lowU true false 0x44884488 target 0x44080488 [14, 23] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c480c480_4 : LowU true 0xc480c480 target 4 :=
  prove_lowU true false 0xc480c480 target 0x44008480 [14, 23, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c088c088_4 : LowU true 0xc088c088 target 4 :=
  prove_lowU true false 0xc088c088 target 0x40088088 [14, 23, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c880c88_3 : LowU true 0xc880c88 target 3 :=
  prove_lowU true false 0xc880c88 target 0x4080c88 [23, 27] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc880088_3 : LowU true 0xcc880088 target 3 :=
  prove_lowU true false 0xcc880088 target 0x44080088 [23, 27, 31] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cc88cc88_6_0 : List Nat := [0x40410a102021002, 0x36200a800020800, 0x209082089800089, 0x840307840840307, 0x102102080009186, 0x101080104805800, 0x2d0104800122002, 0x4102200a149880, 0x4200078003c5044, 0x8802d036226200b, 0x1e100c08e082022, 0x1c826100c1c82cd, 0x1020c20a18a100c, 0x60218a100410a, 0x8410a102182080, 0x362020000009186, 0x438c1c8242082, 0x41049186244120, 0x82080038c1c82cd, 0x8b341041249180, 0x84084030720308b, 0x41049186840307, 0x218a100c1c82cd, 0x84000026002000e, 0x821c2880800800, 0x1471420820851c5]
def trace_cc88cc88_6 : List Nat := trace_cc88cc88_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc88cc88_6 : LowU true 0xcc88cc88 target 6 :=
  prove_lowU_T true false 0xcc88cc88 target 0x44088c88 [14, 23, 27, 31] [0x4000, 0x800000, 0x8000000, 0x80000000] [0xcc08cc08, 0xcc00cc00, 0xcc88cc00, 0xcc88c080, 0xc080c080, 0xcc884400, 0x4c084c08, 0xc888c888, 0x8888cc88, 0xc08cc88, 0x44884488, 0xc480c480, 0xc088c088, 0x88888888, 0xc880c88, 0xcc880088] [5, 4, 5, 5, 3, 4, 4, 4, 4, 4, 4, 4, 4, 2, 3, 3] 5 trace_cc88cc88_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc08cc08_5⟩, ⟨⟨by decide, by decide, by decide, f_cc00cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_cc88cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_cc88c080_5⟩, ⟨⟨by decide, by decide, by decide, f_c080c080_3⟩, ⟨⟨by decide, by decide, by decide, f_cc884400_4⟩, ⟨⟨by decide, by decide, by decide, f_4c084c08_4⟩, ⟨⟨by decide, by decide, by decide, f_c888c888_4⟩, ⟨⟨by decide, by decide, by decide, f_8888cc88_4⟩, ⟨⟨by decide, by decide, by decide, f_c08cc88_4⟩, ⟨⟨by decide, by decide, by decide, f_44884488_4⟩, ⟨⟨by decide, by decide, by decide, f_c480c480_4⟩, ⟨⟨by decide, by decide, by decide, f_c088c088_4⟩, ⟨⟨by decide, by decide, by decide, f_88888888_2⟩, ⟨⟨by decide, by decide, by decide, f_c880c88_3⟩, ⟨⟨by decide, by decide, by decide, f_cc880088_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f300f3c0c0c0c0_7 : LowU true 0xf300f3c0c0c0c0 target 7 :=
  prove_lowU true true 0xf300f3c0c0c0c0 target 0xe000e080c04040 [7, 15, 30, 32, 33, 36, 48, 49, 52] [0xc000c000] [3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000fc0ccc0cc_7 : LowU true 0xf000fc0ccc0cc target 7 :=
  prove_lowU true false 0xf000fc0ccc0cc target 0x30003400c808c [6, 14, 22, 23, 31, 34, 35, 50, 51] [0xc000c000] [3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
