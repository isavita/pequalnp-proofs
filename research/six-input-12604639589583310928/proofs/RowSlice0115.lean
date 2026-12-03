import RowSlice0114

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_f0fcfcf00000000_6_0 : List Nat := [0x9041126003048, 0x44900064000127, 0x82101103047800, 0x43045047107102, 0x900147147301900, 0x3047904900924, 0x8c0082088041121, 0x10000069008c4, 0x2c10c1000043060, 0x1ca1c91861a6001, 0xc180004410a1c7, 0x8400430660012c1, 0x1020829801c7287, 0x10304000b004880, 0x47106108109101, 0x2873012c10c1800, 0x90010000130830a, 0x8801c4284264004, 0x41181800800800, 0x84010112000a2c7, 0x430600011a1004, 0x1e000a2c780004b, 0x900043045060001, 0x8001e6065001901, 0x845800824800805]
def trace_f0fcfcf00000000_6 : List Nat := trace_f0fcfcf00000000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0fcfcf00000000_6 : LowU true 0xf0fcfcf00000000 target 6 :=
  prove_lowU_T true true 0xf0fcfcf00000000 target 0xe0c8ccc00000000 [32, 33, 40, 41, 46, 48, 49, 56] [0x100000000, 0x200000000, 0x10000000000, 0x20000000000, 0x400000000000, 0x1000000000000, 0x2000000000000, 0x100000000000000] [0xf00cf0000000000, 0x303cfcf00000000, 0xf00cfc000000000, 0xf0f000000000000, 0x303030300000000, 0xcfcf00000000, 0xa0acaca00000000, 0xf0fc0c000000000, 0x303c3c300000000, 0x505c5c500000000, 0x505454500000000, 0xa0a8a8a00000000] [4, 5, 5, 2, 2, 3, 4, 4, 4, 3, 2, 2] 5 trace_f0fcfcf00000000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f00cf0000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_303cfcf00000000_5⟩, ⟨⟨by decide, by decide, by decide, f_f00cfc000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_f0f000000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_303030300000000_2⟩, ⟨⟨by decide, by decide, by decide, f_cfcf00000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0acaca00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_f0fc0c000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_303c3c300000000_4⟩, ⟨⟨by decide, by decide, by decide, f_505c5c500000000_3⟩, ⟨⟨by decide, by decide, by decide, f_505454500000000_2⟩, ⟨⟨by decide, by decide, by decide, f_a0a8a8a00000000_2⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e0eee0000000000_5 : LowU true 0xe0eee0000000000 target 5 :=
  prove_lowU true true 0xe0eee0000000000 target 0xe0cac0000000000 [41, 46, 49] [0xee0000000000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ee0000000000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e00ee0000000000_4 : LowU true 0xe00ee0000000000 target 4 :=
  prove_lowU true true 0xe00ee0000000000 target 0xe00ac0000000000 [41, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e04ee4400000000_5 : LowU true 0xe04ee4400000000 target 5 :=
  prove_lowU true true 0xe04ee4400000000 target 0xe04ac4400000000 [41, 46] [0xee4400000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ee4400000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e02ee2200000000_5 : LowU true 0xe02ee2200000000 target 5 :=
  prove_lowU true true 0xe02ee2200000000 target 0xe00ac2000000000 [33, 41, 46, 49] [0xe00ee0000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_e00ee0000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_eee000000000_4 : LowU true 0xeee000000000 target 4 :=
  prove_lowU true true 0xeee000000000 target 0xace000000000 [41, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e00eee000000000_5 : LowU true 0xe00eee000000000 target 5 :=
  prove_lowU true true 0xe00eee000000000 target 0xe00ace000000000 [41, 46] [0xeee000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_eee000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_606666600000000_5 : LowU true 0x606666600000000 target 5 :=
  prove_lowU true true 0x606666600000000 target 0x604246400000000 [33, 41, 46, 49] [0x666600000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_666600000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_a0aaaaa00000000_3 : LowU true 0xa0aaaaa00000000 target 3 :=
  prove_lowU true true 0xa0aaaaa00000000 target 0xa08a8a800000000 [33, 41, 49] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_202e2e200000000_4 : LowU true 0x202e2e200000000 target 4 :=
  prove_lowU true true 0x202e2e200000000 target 0x200a0e000000000 [33, 41, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e0ee0e000000000_4 : LowU true 0xe0ee0e000000000 target 4 :=
  prove_lowU true true 0xe0ee0e000000000 target 0xe0ca0e000000000 [46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40e44ee00000000_3 : LowU true 0x40e44ee00000000 target 3 :=
  prove_lowU true true 0x40e44ee00000000 target 0x40c04ec00000000 [33, 46, 49] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e0e444400000000_3 : LowU true 0xe0e444400000000 target 3 :=
  prove_lowU true true 0xe0e444400000000 target 0xe0c044400000000 [46, 49] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
