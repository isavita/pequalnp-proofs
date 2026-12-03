import RowSlice0123

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_505500004044_4 : LowU true 0x505500004044 target 4 :=
  prove_lowU true false 0x505500004044 target 0x501100000004 [6, 14, 34, 38] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc4044c0cc4044_5 : LowU true 0xc0cc4044c0cc4044 target 5 :=
  prove_lowU true true 0xc0cc4044c0cc4044 target 0x80cc004480c04040 [2, 18, 19, 30, 46, 62] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

def trace_f0ff0000c0cc0000_5_0 : List Nat := [0x880800800800900, 0x840940880800800, 0x800840800800800, 0x8008408008c08c0, 0x8c0880800800, 0x880880800800880, 0x880880840800800, 0x880880880900880, 0x8808c0880940880, 0x8c0]
def trace_f0ff0000c0cc0000_5 : List Nat := trace_f0ff0000c0cc0000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0ff0000c0cc0000_5 : LowU true 0xf0ff0000c0cc0000 target 5 :=
  prove_lowU_T true true 0xf0ff0000c0cc0000 target 0xa0ec000080c00000 [18, 19, 30, 48, 49, 52, 60, 62] [0x40000, 0x80000, 0x40000000, 0x1000000000000, 0x2000000000000, 0x10000000000000, 0x1000000000000000, 0x4000000000000000] [] [] 4 trace_f0ff0000c0cc0000_5
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f05050c0c04040_4 : LowU true 0xf0f05050c0c04040 target 4 :=
  prove_lowU true true 0xf0f05050c0c04040 target 0xa0e0004080c04040 [30, 36, 44, 46, 52, 60, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc4044_3 : LowU true 0xc0cc4044 target 3 :=
  prove_lowU true true 0xc0cc4044 target 0x80c04040 [2, 18, 19, 30] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff005500cc0044_4 : LowU true 0xff005500cc0044 target 4 :=
  prove_lowU true true 0xff005500cc0044 target 0xec004400c00040 [2, 18, 19, 32, 36, 48, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0005000c0004000_2 : LowU true 0xf0005000c0004000 target 2 :=
  prove_lowU true false 0xf0005000c0004000 target 0x5000500040000000 [14, 31, 61, 63] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_f0ff5055c0cc4044_7_0 : List Nat := [0x8001299c00c1043, 0x105800829800805, 0x8001858009e78c0, 0x809409c58c01a7, 0xc10c10c5041a80, 0x250010c10c10c1, 0x62024005165020, 0x24005166021001, 0x14106902a001063, 0x161001041aa2002, 0x810c10c10c10c1, 0x200010650010c1, 0x438009c08c0800, 0x44084900086043, 0x29009400a1001, 0xa000410aa001063, 0xe0029020020000, 0xa40240021010c1, 0xa40182880041840, 0x1042181062002, 0x849000a49000a8, 0x21001041122002, 0x438008c08c0800, 0x7000900081043, 0x820810c10c71a0, 0x29001e3007840, 0x9000a5002041063, 0x8c0000086900081, 0x1630068058001e4, 0x8000820810c10c7, 0xa400410478c0a64, 0x438008c08c0180, 0x20028000002043, 0x411010c10e0020, 0x1c6186001042081, 0xa4002082043043, 0x860411e9001047, 0x1aa0010418e3002, 0x42a00041081]
def trace_f0ff5055c0cc4044_7 : List Nat := trace_f0ff5055c0cc4044_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0ff5055c0cc4044_7 : LowU true 0xf0ff5055c0cc4044 target 7 :=
  prove_lowU_T true true 0xf0ff5055c0cc4044 target 0xa0ec004480c04040 [2, 18, 19, 30, 32, 36, 44, 46, 48, 49, 52, 60, 62] [0x4, 0x40000, 0x80000, 0x40000000, 0x100000000, 0x1000000000, 0x100000000000, 0x400000000000, 0x1000000000000, 0x2000000000000, 0x10000000000000, 0x1000000000000000, 0x4000000000000000] [0x505500004044, 0xc0cc4044c0cc4044, 0xf0ff0000c0cc0000, 0xf0f05050c0c04040, 0xc0cc4044, 0xff005500cc0044, 0xf0005000c0004000] [4, 5, 5, 4, 3, 4, 2] 6 trace_f0ff5055c0cc4044_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_505500004044_4⟩, ⟨⟨by decide, by decide, by decide, f_c0cc4044c0cc4044_5⟩, ⟨⟨by decide, by decide, by decide, f_f0ff0000c0cc0000_5⟩, ⟨⟨by decide, by decide, by decide, f_f0f05050c0c04040_4⟩, ⟨⟨by decide, by decide, by decide, f_c0cc4044_3⟩, ⟨⟨by decide, by decide, by decide, f_ff005500cc0044_4⟩, ⟨⟨by decide, by decide, by decide, f_f0005000c0004000_2⟩, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
