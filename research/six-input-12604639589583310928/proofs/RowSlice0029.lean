import RowSlice0028

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_88c0c00088c0c0_6 : LowU true 0x88c0c00088c0c0 target 6 :=
  prove_lowU true true 0x88c0c00088c0c0 target 0x8880c000804040 [7, 15, 19, 46] [0xc0000000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888c0c08888c0c0_6 : LowU true 0x8888c0c08888c0c0 target 6 :=
  prove_lowU true true 0x8888c0c08888c0c0 target 0x888880c088804040 [7, 15, 19, 46] [0x88c0c00088c0c0] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_88c0c00088c0c0_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4040c0004040c000_5 : LowU true 0x4040c0004040c000 target 5 :=
  prove_lowU true false 0x4040c0004040c000 target 0x4000400040008000 [14, 22, 47, 54] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4040c0c04040c0c0_5 : LowU true 0x4040c0c04040c0c0 target 5 :=
  prove_lowU true true 0x4040c0c04040c0c0 target 0x4080c000404040 [7, 15, 30, 46, 62] [0x4040c0004040c000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4040c0004040c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8080000c8c8c0c0_6 : LowU true 0x8080000c8c8c0c0 target 6 :=
  prove_lowU true true 0x8080000c8c8c0c0 target 0x808000088c04040 [7, 15, 19, 30] [0xc0c0c0c0] [4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c808c000c808c000_5 : LowU true 0xc808c000c808c000 target 5 :=
  prove_lowU true true 0xc808c000c808c000 target 0x8808800088004000 [15, 19, 30, 46, 62] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_808c0c00808c0c0_5 : LowU true 0x808c0c00808c0c0 target 5 :=
  prove_lowU true true 0x808c0c00808c0c0 target 0x80880c008004040 [7, 15, 19, 46] [0xc0c00000c0c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4848404048484040_5 : LowU true 0x4848404048484040 target 5 :=
  prove_lowU true true 0x4848404048484040 target 0x848004008404040 [19, 30, 46, 62] [0x4848000048480000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4848000048480000_4⟩, True.intro⟩ (by decide +kernel)

def trace_c800c000c800c000_4_0 : List Nat := [0x860800821800000, 0x820800861840, 0x800800800820800, 0x8a0800822800020, 0x8008208008a2840, 0x861840860800821, 0x800800000820800, 0x800000000800800, 0x800800840800800, 0x840800840800800]
def trace_c800c000c800c000_4 : List Nat := trace_c800c000c800c000_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c800c000c800c000_4 : LowU true 0xc800c000c800c000 target 4 :=
  prove_lowU_T true true 0xc800c000c800c000 target 0x8800800088004000 [15, 30, 46, 62] [0x8000, 0x40000000, 0x400000000000, 0x4000000000000000] [] [] 3 trace_c800c000c800c000_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4040404040404040_2 : LowU true 0x4040404040404040 target 2 :=
  prove_lowU true true 0x4040404040404040 target 0x40004000404040 [30, 46, 62] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8c800c008c800c0_4 : LowU true 0x8c800c008c800c0 target 4 :=
  prove_lowU true true 0x8c800c008c800c0 target 0x8c800c008c00040 [7, 19] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_c8c8c0c0c8c8c0c0_7_0 : List Nat := [0x186286840144105, 0x45141186806800, 0x1071469068c0145, 0xc2088104804800, 0x1c11c1062880042, 0x18b1a10008e0800, 0x4930c2830c3840, 0xa8ca84028a049, 0x85900145022820, 0x16000000b0a3002, 0x411c110c10c145, 0x91c9047041]
def trace_c8c8c0c0c8c8c0c0_7 : List Nat := trace_c8c8c0c0c8c8c0c0_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c8c0c0c8c8c0c0_7 : LowU true 0xc8c8c0c0c8c8c0c0 target 7 :=
  prove_lowU_T true true 0xc8c8c0c0c8c8c0c0 target 0x88c880c088c04040 [7, 15, 19, 30, 46, 62] [0x80, 0x8000, 0x80000, 0x40000000, 0x400000000000, 0x4000000000000000] [0xc0c0c0c0c0c0c0c0, 0x8888c0c08888c0c0, 0x4040c0c04040c0c0, 0xc0c00000c0c0, 0x8080000c8c8c0c0, 0xc8c8c0c0, 0xc808c000c808c000, 0x808c0c00808c0c0, 0x4848404048484040, 0xc800c000c800c000, 0x4040404040404040, 0x8c800c008c800c0] [5, 6, 5, 4, 6, 5, 5, 5, 5, 4, 2, 4] 6 trace_c8c8c0c0c8c8c0c0_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0c0c0c0c0c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_8888c0c08888c0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_4040c0c04040c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_8080000c8c8c0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_c8c8c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c808c000c808c000_5⟩, ⟨⟨by decide, by decide, by decide, f_808c0c00808c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_4848404048484040_5⟩, ⟨⟨by decide, by decide, by decide, f_c800c000c800c000_4⟩, ⟨⟨by decide, by decide, by decide, f_4040404040404040_2⟩, ⟨⟨by decide, by decide, by decide, f_8c800c008c800c0_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cf00c000c000c000_6 : LowU true 0xcf00c000c000c000 target 6 :=
  prove_lowU true true 0xcf00c000c000c000 target 0x8e00800080004000 [15, 30, 46, 56, 62] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0f00000c0c0_5 : LowU true 0xc0f00000c0c0 target 5 :=
  prove_lowU true true 0xc0f00000c0c0 target 0x80e000004040 [7, 15, 36, 46] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50505050c0c0c0c0_6 : LowU true 0x50505050c0c0c0c0 target 6 :=
  prove_lowU true false 0x50505050c0c0c0c0 target 0x5010501040008080 [6, 14, 22, 23, 31, 38, 54] [0x50505050c000c000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_50505050c000c000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000c000c000_5 : LowU true 0xff000000c000c000 target 5 :=
  prove_lowU true true 0xff000000c000c000 target 0xae00000080004000 [15, 30, 56, 60, 62] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cf000000c000c000_5 : LowU true 0xcf000000c000c000 target 5 :=
  prove_lowU true true 0xcf000000c000c000 target 0x8e00000080004000 [15, 30, 56, 62] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cfcf0000c0c0c0c0_6 : LowU true 0xcfcf0000c0c0c0c0 target 6 :=
  prove_lowU true true 0xcfcf0000c0c0c0c0 target 0x8ecc000080c04040 [7, 15, 30, 48, 49, 56, 62] [0xcf000000c000c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cf000000c000c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00000c0c0c0c0_5 : LowU true 0xf00000c0c0c0c0 target 5 :=
  prove_lowU true true 0xf00000c0c0c0c0 target 0xe0000080c04040 [7, 15, 30, 52] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f00000c0c0c0c0_5 : LowU true 0xf0f00000c0c0c0c0 target 5 :=
  prove_lowU true true 0xf0f00000c0c0c0c0 target 0xa0e0000080c04040 [7, 15, 30, 52, 60, 62] [0xf00000c0c0c0c0] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f00000c0c0c0c0_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
