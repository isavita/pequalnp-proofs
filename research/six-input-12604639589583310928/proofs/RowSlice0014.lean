import RowSlice0013

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_4477000044440000_6_0 : List Nat := [0x83082044101000, 0x8408608008a4880, 0xc18808a0800864, 0x8c1800061061001, 0x800e1003803800, 0x8400630010a0002, 0x820448000440c3, 0x800121120004083, 0xc10c1000840004, 0x61001800061001, 0x200020a1002800, 0x1120000020, 0x840060001840064, 0x830000e0020001, 0x880041101042083, 0x1840062000001, 0x830a0001840060, 0x640030000e0002, 0x800061001900880, 0x820c2800061001, 0x1880040003800, 0xe2021001800040, 0xc2080001061004, 0x841840043043042, 0x208a0022062001, 0xc18000c30c0820, 0x820228408400c1, 0x800840062001084, 0x620010c1820800, 0x64000004840100, 0x1840060001840, 0x830830000e0020, 0x840064001101042, 0x22001840062001, 0x10840820000e0, 0x30410c1840062, 0x10840820000e0, 0x1043800840062, 0x840043064022062, 0xe0023062001841, 0x840820038400e0, 0x84082000062001, 0x61001840062001, 0x840063001800880, 0xc3]
def trace_4477000044440000_6 : List Nat := trace_4477000044440000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4477000044440000_6 : LowU true 0x4477000044440000 target 6 :=
  prove_lowU_T true false 0x4477000044440000 target 0x4013000044040000 [22, 50, 53, 54, 58] [0x400000, 0x4000000000000, 0x20000000000000, 0x40000000000000, 0x400000000000000] [0x4444000044440000, 0x4400000044440000, 0x77000000440000, 0x4477000000000000] [3, 3, 4, 4] 5 trace_4477000044440000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000044440000_3⟩, ⟨⟨by decide, by decide, by decide, f_4400000044440000_3⟩, ⟨⟨by decide, by decide, by decide, f_77000000440000_4⟩, ⟨⟨by decide, by decide, by decide, f_4477000000000000_4⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c80000_3 : LowU true 0xc8c80000 target 3 :=
  prove_lowU true true 0xc8c80000 target 0x88c00000 [19, 30] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fa000000c80000_4 : LowU true 0xfa000000c80000 target 4 :=
  prove_lowU true true 0xfa000000c80000 target 0xe8000000c00000 [19, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa000088880000_3 : LowU true 0xaa000088880000 target 3 :=
  prove_lowU true true 0xaa000088880000 target 0xa8000088800000 [19, 49] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fa000000000000_2 : LowU true 0xfa000000000000 target 2 :=
  prove_lowU true true 0xfa000000000000 target 0xe8000000000000 [49, 52] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00000c0c00000_2 : LowU true 0xf00000c0c00000 target 2 :=
  prove_lowU true true 0xf00000c0c00000 target 0xe0000080c00000 [30, 52] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
