import RowSlice0033

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000c00000c000c0_4 : LowU true 0xc000c00000c000c0 target 4 :=
  prove_lowU true true 0xc000c00000c000c0 target 0x8000800000c00040 [7, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c00000cc00c0_5 : LowU true 0xcc00c00000cc00c0 target 5 :=
  prove_lowU true true 0xcc00c00000cc00c0 target 0x8c00800000c00040 [7, 18, 19, 46, 62] [0xc000c00000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c00000c000c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44004000cc00c0_3 : LowU true 0x44004000cc00c0 target 3 :=
  prove_lowU true true 0x44004000cc00c0 target 0x44004000c00040 [7, 18, 19] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444000000cc0000_3 : LowU true 0x4444000000cc0000 target 3 :=
  prove_lowU true true 0x4444000000cc0000 target 0x444000000c00000 [18, 19, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444404000440040_3 : LowU true 0x4444404000440040 target 3 :=
  prove_lowU true true 0x4444404000440040 target 0x444004000400040 [18, 46, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_4444404000cc00c0_5_0 : List Nat := [0x800020e0002800, 0x900041043080004, 0x8000a0002121004, 0x800840840800840, 0x1028000e1003, 0x4121020002082, 0x20630018c0121, 0x41084840124021, 0x640018c08408c0]
def trace_4444404000cc00c0_5 : List Nat := trace_4444404000cc00c0_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444404000cc00c0_5 : LowU true 0x4444404000cc00c0 target 5 :=
  prove_lowU_T true true 0x4444404000cc00c0 target 0x444004000c00040 [7, 18, 19, 46, 62] [0x80, 0x40000, 0x80000, 0x400000000000, 0x4000000000000000] [0x44004000cc00c0, 0x4444000000cc0000, 0x4444404000440040, 0xcc00c0] [3, 3, 3, 2] 4 trace_4444404000cc00c0_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44004000cc00c0_3⟩, ⟨⟨by decide, by decide, by decide, f_4444000000cc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_4444404000440040_3⟩, ⟨⟨by decide, by decide, by decide, f_cc00c0_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc88c08000880080_4 : LowU true 0xcc88c08000880080 target 4 :=
  prove_lowU true true 0xcc88c08000880080 target 0x8c88808000800000 [7, 19, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc0c0000c00c0_4 : LowU true 0xc0cc0c0000c00c0 target 4 :=
  prove_lowU true true 0xc0cc0c0000c00c0 target 0xc0c80c000000040 [7, 18, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccccc0c000cc00c0_6 : LowU true 0xccccc0c000cc00c0 target 6 :=
  prove_lowU true true 0xccccc0c000cc00c0 target 0x8ccc80c000c00040 [7, 18, 19, 46, 62] [0xc0c0000000c0, 0x8888c0c0008800c0, 0xc0c000cc00c0, 0xcccc000000cc0000, 0xcc00c00000cc00c0, 0x4444404000cc00c0, 0x4444404000440040, 0xcc88c08000880080, 0xc0cc0c0000c00c0] [3, 5, 5, 4, 5, 5, 3, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0000000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_8888c0c0008800c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c000cc00c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc000000cc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00c00000cc00c0_5⟩, ⟨⟨by decide, by decide, by decide, f_4444404000cc00c0_5⟩, ⟨⟨by decide, by decide, by decide, f_4444404000440040_3⟩, ⟨⟨by decide, by decide, by decide, f_cc88c08000880080_4⟩, ⟨⟨by decide, by decide, by decide, f_c0cc0c0000c00c0_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555000000440000_4 : LowU true 0x5555000000440000 target 4 :=
  prove_lowU true false 0x5555000000440000 target 0x5111000000040000 [22, 50, 54, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_f0ff0f000000000_5_0 : List Nat := [0x9009228808a4880, 0x8a38808a2880924, 0x800923800920800, 0x8a08009258c08a0, 0x8409208008a5840, 0x9258c09208008a5, 0x8009218408a0800, 0x9208008a18008a0, 0x800820800922880, 0x920800822]
def trace_f0ff0f000000000_5 : List Nat := trace_f0ff0f000000000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0ff0f000000000_5 : LowU true 0xf0ff0f000000000 target 5 :=
  prove_lowU_T true true 0xf0ff0f000000000 target 0xe0ca0e000000000 [36, 44, 46, 48, 49, 56] [0x1000000000, 0x100000000000, 0x400000000000, 0x1000000000000, 0x2000000000000, 0x100000000000000] [] [] 4 trace_f0ff0f000000000_5
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
