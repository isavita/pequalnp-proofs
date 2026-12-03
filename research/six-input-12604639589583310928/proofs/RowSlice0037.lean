import RowSlice0036

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_55ff000044cc0000_6_0 : List Nat := [0x410c20c20e3002, 0xe00038838000c8, 0x102102102102280, 0x8800448800a1002, 0xa085080001101, 0x8802e00078001e4, 0xb0c124120134b, 0x8002cb8802cd2e2, 0x84008408408a003, 0x1122002302182, 0x201880049046062, 0x327006800900181, 0x8408408a0e200c, 0x1060a20029028c0, 0x1c38000c0062001, 0x79401c1282142, 0x62025022022020, 0x8801a5800049048, 0x1a2800925900922]
def trace_55ff000044cc0000_6 : List Nat := trace_55ff000044cc0000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55ff000044cc0000_6 : LowU true 0x55ff000044cc0000 target 6 :=
  prove_lowU_T true false 0x55ff000044cc0000 target 0x51130000440c0000 [22, 23, 50, 51, 53, 54, 55, 58] [0x400000, 0x800000, 0x4000000000000, 0x8000000000000, 0x20000000000000, 0x40000000000000, 0x80000000000000, 0x400000000000000] [0xff000000cc0000, 0x5555000044440000, 0x55ff000000000000, 0x50fa000040c80000, 0x55f0000044c00000, 0x44cc000044cc0000, 0x5500000044000000, 0x5500000044cc0000, 0x5533000044000000, 0x55aa000044880000, 0x50f0000044cc0000, 0x1133000044cc0000, 0x50f000044cc0000] [4, 4, 4, 5, 4, 3, 2, 4, 4, 4, 3, 3, 3] 5 trace_55ff000044cc0000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff000000cc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_5555000044440000_4⟩, ⟨⟨by decide, by decide, by decide, f_55ff000000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_50fa000040c80000_5⟩, ⟨⟨by decide, by decide, by decide, f_55f0000044c00000_4⟩, ⟨⟨by decide, by decide, by decide, f_44cc000044cc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_5500000044000000_2⟩, ⟨⟨by decide, by decide, by decide, f_5500000044cc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_5533000044000000_4⟩, ⟨⟨by decide, by decide, by decide, f_55aa000044880000_4⟩, ⟨⟨by decide, by decide, by decide, f_50f0000044cc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_1133000044cc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_50f000044cc0000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44cc40c0_4 : LowU true 0x44cc40c0 target 4 :=
  prove_lowU true false 0x44cc40c0 target 0x440c0080 [6, 14, 22, 23] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_55ff50f044cc40c0_8_0 : List Nat := [0x821a0002141045, 0x1258400820a4900, 0x11041a0004104, 0x410699c00411a2, 0x450450420c0800, 0x45045041800044, 0x810a3001102840, 0x1011829c0086081, 0x1061250010449c0, 0xc6067001181106, 0x1101141141083, 0x840045043041060, 0x810428c0042102, 0x430820c2900081, 0x40c1041127004, 0xc19c00430c312c, 0x3041]
def trace_55ff50f044cc40c0_8 : List Nat := trace_55ff50f044cc40c0_8_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55ff50f044cc40c0_8 : LowU true 0x55ff50f044cc40c0 target 8 :=
  prove_lowU_T true false 0x55ff50f044cc40c0 target 0x51135010440c0080 [6, 14, 22, 23, 37, 38, 39, 50, 51, 53, 54, 55, 58] [0x40, 0x4000, 0x400000, 0x800000, 0x2000000000, 0x4000000000, 0x8000000000, 0x4000000000000, 0x8000000000000, 0x20000000000000, 0x40000000000000, 0x80000000000000, 0x400000000000000] [0x50f0000040c0, 0x5555505044444040, 0x44cc40c044cc40c0, 0xff00f000cc00c0, 0x55ff000044cc0000, 0x44cc40c0] [5, 6, 6, 6, 6, 4] 7 trace_55ff50f044cc40c0_8
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_50f0000040c0_5⟩, ⟨⟨by decide, by decide, by decide, f_5555505044444040_6⟩, ⟨⟨by decide, by decide, by decide, f_44cc40c044cc40c0_6⟩, ⟨⟨by decide, by decide, by decide, f_ff00f000cc00c0_6⟩, ⟨⟨by decide, by decide, by decide, f_55ff000044cc0000_6⟩, ⟨⟨by decide, by decide, by decide, f_44cc40c0_4⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc0000c0cc000_6 : LowU true 0xc0cc0000c0cc000 target 6 :=
  prove_lowU true true 0xc0cc0000c0cc000 target 0xc0c800008004000 [15, 18, 19, 26, 46] [0xc00c0000c00c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00c0000c00c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc0c00c00c000_6 : LowU true 0xc0cc0c00c00c000 target 6 :=
  prove_lowU true true 0xc0cc0c00c00c000 target 0xc0c80c008004000 [15, 26, 46] [0xc00c0000c00c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00c0000c00c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c08c0800c08c080_6 : LowU true 0xc08c0800c08c080 target 6 :=
  prove_lowU true true 0xc08c0800c08c080 target 0xc08808008004000 [7, 15, 19, 26, 46] [0xc00c0000c00c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00c0000c00c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c04c0400c04c040_6 : LowU true 0xc04c0400c04c040 target 6 :=
  prove_lowU true true 0xc04c0400c04c040 target 0xc04804008004040 [15, 18, 26, 46] [0xc00c0000c00c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00c0000c00c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00c0c00c00c0c0_6 : LowU true 0xc00c0c00c00c0c0 target 6 :=
  prove_lowU true true 0xc00c0c00c00c0c0 target 0xc0080c008004040 [7, 15, 26, 46] [0xc00c0000c00c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00c0000c00c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c00c0cc0c0_5 : LowU true 0xc0c00c0cc0c0 target 5 :=
  prove_lowU true false 0xc0c00c0cc0c0 target 0x4000040c8080 [6, 14, 27, 38, 39, 47] [0xc0c00000c0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc0c00000c0c0_5 : LowU true 0xc0cc0c00000c0c0 target 5 :=
  prove_lowU true true 0xc0cc0c00000c0c0 target 0xc0c80c000004040 [7, 15, 46] [0xc0c00000c0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40c40c0040c40c0_5 : LowU true 0x40c40c0040c40c0 target 5 :=
  prove_lowU true true 0x40c40c0040c40c0 target 0x40c00c000004040 [7, 18, 19, 26, 46] [0x404404004044040] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_404404004044040_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40440400c0cc0c0_5 : LowU true 0x40440400c0cc0c0 target 5 :=
  prove_lowU true false 0x40440400c0cc0c0 target 0x4000040c8080 [6, 14, 27, 38, 50, 58] [0xc0cc0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0cc0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80880800c0cc0c0_5 : LowU true 0x80880800c0cc0c0 target 5 :=
  prove_lowU true true 0x80880800c0cc0c0 target 0x808808008004040 [7, 15, 18, 19, 26] [0xc0cc0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0cc0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c00000c0cc0c0_5 : LowU true 0xc0c00000c0cc0c0 target 5 :=
  prove_lowU true true 0xc0c00000c0cc0c0 target 0xc0c000008004040 [7, 15, 18, 19, 26] [0xc0cc0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0cc0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c40400c0c4040_5 : LowU true 0xc0c40400c0c4040 target 5 :=
  prove_lowU true true 0xc0c40400c0c4040 target 0xc0c004008004040 [18, 19, 26, 46] [0x404404004044040] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_404404004044040_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc0c00c0c0000_4 : LowU true 0xc0cc0c00c0c0000 target 4 :=
  prove_lowU true true 0xc0cc0c00c0c0000 target 0xc0c80c008000000 [18, 19, 26, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc0c008088080_4 : LowU true 0xc0cc0c008088080 target 4 :=
  prove_lowU true true 0xc0cc0c008088080 target 0xc0c80c008000000 [7, 15, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
