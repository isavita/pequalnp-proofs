import RowSlice0090

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_444444444c4c4c4c_7_0 : List Nat := [0x10d840101001900, 0x282083362002105, 0x1042240051081c8, 0x1c83420c8900082, 0x1440c40c49400c6, 0x8000820a1120004, 0x42044045041883, 0x44040840144282, 0x2432c32e0003109, 0x80008284b8001c9, 0x1872212210020c8, 0x1041220e0002082, 0x8400830e5800082, 0x84305107280866, 0x9400c61c6182302, 0x3020823041440c4, 0x9400c61c8908800, 0x8001051031030c4, 0x883800082084844, 0x3]
def trace_444444444c4c4c4c_7 : List Nat := trace_444444444c4c4c4c_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444444444c4c4c4c_7 : LowU true 0x444444444c4c4c4c target 7 :=
  prove_lowU_T true false 0x444444444c4c4c4c target 0x40004000440c0c0c [6, 14, 22, 27, 34, 38, 42, 50, 54, 58] [0x40, 0x4000, 0x400000, 0x8000000, 0x400000000, 0x4000000000, 0x40000000000, 0x4000000000000, 0x40000000000000, 0x400000000000000] [0x4444444444444444, 0x440044004c084c08, 0x440044004c004c00, 0x444400004c4c0000, 0x444400004c4c0808, 0x404040404c4c4c4c, 0x444444440c0c0c0c, 0x4c4c4c4c, 0x444408084c4c, 0x4040404048484848, 0x444400004c4c, 0x4040404040404040, 0x4444444408080808] [5, 6, 5, 5, 6, 5, 5, 4, 5, 5, 4, 2, 4] 6 trace_444444444c4c4c4c_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444444444444444_5⟩, ⟨⟨by decide, by decide, by decide, f_440044004c084c08_6⟩, ⟨⟨by decide, by decide, by decide, f_440044004c004c00_5⟩, ⟨⟨by decide, by decide, by decide, f_444400004c4c0000_5⟩, ⟨⟨by decide, by decide, by decide, f_444400004c4c0808_6⟩, ⟨⟨by decide, by decide, by decide, f_404040404c4c4c4c_5⟩, ⟨⟨by decide, by decide, by decide, f_444444440c0c0c0c_5⟩, ⟨⟨by decide, by decide, by decide, f_4c4c4c4c_4⟩, ⟨⟨by decide, by decide, by decide, f_444408084c4c_5⟩, ⟨⟨by decide, by decide, by decide, f_4040404048484848_5⟩, ⟨⟨by decide, by decide, by decide, f_444400004c4c_4⟩, ⟨⟨by decide, by decide, by decide, f_4040404040404040_2⟩, ⟨⟨by decide, by decide, by decide, f_4444444408080808_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_445500004444_5 : LowU true 0x445500004444 target 5 :=
  prove_lowU true false 0x445500004444 target 0x401100000404 [6, 14, 34, 38, 42] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_555500004444_5 : LowU true 0x555500004444 target 5 :=
  prove_lowU true false 0x555500004444 target 0x511100000404 [6, 14, 34, 38, 42] [0x445500004444] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_445500004444_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8084c0008084c00_5 : LowU true 0x8084c0008084c00 target 5 :=
  prove_lowU true true 0x8084c0008084c00 target 0x8080c0008004000 [10, 11, 19, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444400004400_4 : LowU true 0x444400004400 target 4 :=
  prove_lowU true true 0x444400004400 target 0x44400004000 [10, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8084c4c08004c00_5 : LowU true 0x8084c4c08004c00 target 5 :=
  prove_lowU true true 0x8084c4c08004c00 target 0x8080c4c08004000 [10, 11, 46] [0x444400004400] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444000004440_4 : LowU true 0x444000004440 target 4 :=
  prove_lowU true true 0x444000004440 target 0x44000004040 [10, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8004c4008004c40_5 : LowU true 0x8004c4008004c40 target 5 :=
  prove_lowU true true 0x8004c4008004c40 target 0x8000c4008004040 [10, 11, 46] [0x444000004440] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444000004440_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8004c0008084c4c_5 : LowU true 0x8004c0008084c4c target 5 :=
  prove_lowU true false 0x8004c0008084c4c target 0x400000080c0c [6, 14, 27, 42, 43, 59] [0x8004c0008004c00] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_8004c0008004c00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404008084c4c_4 : LowU true 0x404008084c4c target 4 :=
  prove_lowU true false 0x404008084c4c target 0x400000080c0c [6, 14, 27, 38] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8084c4c08080808_4 : LowU true 0x8084c4c08080808 target 4 :=
  prove_lowU true true 0x8084c4c08080808 target 0x8080c4c08000000 [3, 11, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8084c4c08080000_3 : LowU true 0x8084c4c08080000 target 3 :=
  prove_lowU true true 0x8084c4c08080000 target 0x8080c4c08000000 [19, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_808000008084c4c_3 : LowU true 0x808000008084c4c target 3 :=
  prove_lowU true false 0x808000008084c4c target 0x80c0c [6, 14, 27, 51, 59] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_8084c4c08084c4c_6_0 : List Nat := [0x2c920096594024a, 0x309104900103041, 0x1422c4107103041, 0x820800042042082, 0x1041c40c104c240, 0x4120904104000a, 0x82142082000081, 0x821422c20a5002, 0xa040900042042, 0x4104c301280320, 0x821422c4107108, 0x28000234b082142, 0x82000604104c309, 0x965940360960025, 0x1421041c408218c, 0x107103041041082, 0x420420821422c4]
def trace_8084c4c08084c4c_6 : List Nat := trace_8084c4c08084c4c_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8084c4c08084c4c_6 : LowU true 0x8084c4c08084c4c target 6 :=
  prove_lowU_T true true 0x8084c4c08084c4c target 0x8080c4c08004040 [2, 3, 10, 11, 19, 46] [0x4, 0x8, 0x400, 0x800, 0x80000, 0x400000000000] [0x444400004444, 0x8084c0008084c00, 0x444408084c4c, 0x8084c4c08004c00, 0x8004c4008004c40, 0x8004c0008004c00, 0x8004c0008084c4c, 0x808080808080808, 0x404008084c4c, 0x8084c4c08080808, 0x808404008084040, 0x8084c4c08080000, 0x808000008084c4c] [4, 5, 5, 5, 5, 4, 5, 2, 4, 4, 4, 3, 3] 5 trace_8084c4c08084c4c_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, ⟨⟨by decide, by decide, by decide, f_8084c0008084c00_5⟩, ⟨⟨by decide, by decide, by decide, f_444408084c4c_5⟩, ⟨⟨by decide, by decide, by decide, f_8084c4c08004c00_5⟩, ⟨⟨by decide, by decide, by decide, f_8004c4008004c40_5⟩, ⟨⟨by decide, by decide, by decide, f_8004c0008004c00_4⟩, ⟨⟨by decide, by decide, by decide, f_8004c0008084c4c_5⟩, ⟨⟨by decide, by decide, by decide, f_808080808080808_2⟩, ⟨⟨by decide, by decide, by decide, f_404008084c4c_4⟩, ⟨⟨by decide, by decide, by decide, f_8084c4c08080808_4⟩, ⟨⟨by decide, by decide, by decide, f_808404008084040_4⟩, ⟨⟨by decide, by decide, by decide, f_8084c4c08080000_3⟩, ⟨⟨by decide, by decide, by decide, f_808000008084c4c_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
