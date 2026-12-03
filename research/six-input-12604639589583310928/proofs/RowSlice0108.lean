import RowSlice0107

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000000cc00cc00_5 : LowU true 0xc000000cc00cc00 target 5 :=
  prove_lowU true false 0xc000000cc00cc00 target 0x44008c00 [14, 27, 31, 58, 59] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44000000cc00cc00_5 : LowU true 0x44000000cc00cc00 target 5 :=
  prove_lowU true false 0x44000000cc00cc00 target 0x4000000044008c00 [14, 27, 31, 58] [0xcc00cc00] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc00_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c4000000c400c400_5 : LowU true 0xc4000000c400c400 target 5 :=
  prove_lowU true false 0xc4000000c400c400 target 0x4000000044008400 [14, 31, 58, 63] [0xc400c400] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c400c400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000000c000c000_3 : LowU true 0xc0000000c000c000 target 3 :=
  prove_lowU true false 0xc0000000c000c000 target 0x4000000040008000 [14, 31, 63] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_440000004400cc00_4 : LowU true 0x440000004400cc00 target 4 :=
  prove_lowU true false 0x440000004400cc00 target 0x4000000044008c00 [14, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00000044004400_4 : LowU true 0xcc00000044004400 target 4 :=
  prove_lowU true false 0xcc00000044004400 target 0x4000000044000400 [14, 58, 59, 63] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000000c00cc00_4 : LowU true 0xc0000000c00cc00 target 4 :=
  prove_lowU true false 0xc0000000c00cc00 target 0x4008c00 [14, 27, 58, 59] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0000000000cc00_4 : LowU true 0xcc0000000000cc00 target 4 :=
  prove_lowU true false 0xcc0000000000cc00 target 0x4000000000008c00 [14, 58, 59, 63] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000000c000cc00_4 : LowU true 0xc0000000c000cc00 target 4 :=
  prove_lowU true false 0xc0000000c000cc00 target 0x4000000040008c00 [14, 31, 63] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000c000c000_4 : LowU true 0xcc000000c000c000 target 4 :=
  prove_lowU true true 0xcc000000c000c000 target 0x8c00000080004000 [15, 30, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000cc000000_2 : LowU true 0xcc000000cc000000 target 2 :=
  prove_lowU true true 0xcc000000cc000000 target 0x8c00000088000000 [26, 30, 62] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000cc008800_3 : LowU true 0xcc000000cc008800 target 3 :=
  prove_lowU true false 0xcc000000cc008800 target 0x4000000044008800 [27, 31, 58, 59, 63] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cc000000cc00cc00_6_0 : List Nat := [0x70218e100a2cc, 0x3c708a1c20821c0, 0x80008a082800248, 0x285104121009840, 0x920f1e0005145, 0x830a20010411e0, 0x2186100d144104, 0x3ca2c2082180006, 0x8008c039018608d, 0x144104082089000, 0x1868008003e000b, 0x1020c2241041390, 0x21820009205104, 0x20c2301041386, 0x8c0800382186180, 0x2100d086082800, 0x8c08c03420c22a2, 0x4104e3c510410a, 0xe306186002880, 0x8200238e3023820, 0x83082144104087, 0x144104]
def trace_cc000000cc00cc00_6 : List Nat := trace_cc000000cc00cc00_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000cc00cc00_6 : LowU true 0xcc000000cc00cc00 target 6 :=
  prove_lowU_T true false 0xcc000000cc00cc00 target 0x4000000044008c00 [14, 27, 31, 58, 59, 63] [0x4000, 0x8000000, 0x80000000, 0x400000000000000, 0x800000000000000, 0x8000000000000000] [0xc000000cc00cc00, 0xcc00cc00, 0x44000000cc00cc00, 0xc4000000c400c400, 0x4c0000004c004c00, 0x4400000044004400, 0xc0000000c000c000, 0x440000004400cc00, 0xcc00000044004400, 0xc0000000c00cc00, 0xcc000000cc00c000, 0xcc0000000000cc00, 0xc0000000c000cc00, 0xcc000000c000c000, 0xcc000000cc000000, 0xcc000000cc008800] [5, 4, 5, 5, 5, 3, 3, 4, 4, 4, 4, 4, 4, 4, 2, 3] 5 trace_cc000000cc00cc00_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000000cc00cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_cc00cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_44000000cc00cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_c4000000c400c400_5⟩, ⟨⟨by decide, by decide, by decide, f_4c0000004c004c00_5⟩, ⟨⟨by decide, by decide, by decide, f_4400000044004400_3⟩, ⟨⟨by decide, by decide, by decide, f_c0000000c000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_440000004400cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00000044004400_4⟩, ⟨⟨by decide, by decide, by decide, f_c0000000c00cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cc00c000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc0000000000cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_c0000000c000cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_cc000000c000c000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cc000000_2⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cc008800_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c00004c4c4c4c_6 : LowU true 0x4c4c00004c4c4c4c target 6 :=
  prove_lowU true false 0x4c4c00004c4c4c4c target 0x40000000440c0c0c [6, 14, 22, 27, 50, 51, 54, 58, 59] [0x4c0000004c004c00] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c0000004c004c00_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7777000000000000_5 : LowU true 0x7777000000000000 target 5 :=
  prove_lowU true false 0x7777000000000000 target 0x5113000000000000 [50, 53, 54, 57, 58, 61] [0x6666000000000000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_6666000000000000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fa000000c800c8_5 : LowU true 0xfa000000c800c8 target 5 :=
  prove_lowU true true 0xfa000000c800c8 target 0xe8000000c00040 [3, 7, 19, 49, 52] [0xfa000000c80000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fa000000c80000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f5000000c40000_3 : LowU true 0xf5000000c40000 target 3 :=
  prove_lowU true true 0xf5000000c40000 target 0xe4000000c00000 [18, 48, 52] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
