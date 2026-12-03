import RowSlice0008

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8004c0008004c00_4 : LowU true 0x8004c0008004c00 target 4 :=
  prove_lowU true true 0x8004c0008004c00 target 0x8000c0008004000 [10, 11, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40004c0040004c00_4 : LowU true 0x40004c0040004c00 target 4 :=
  prove_lowU true false 0x40004c0040004c00 target 0x4000400040000c00 [14, 42, 43] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000c000c000c00_2 : LowU true 0xc000c000c000c00 target 2 :=
  prove_lowU true true 0xc000c000c000c00 target 0xc000c0008000000 [10, 11, 26] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c004c000c000c00_3 : LowU true 0x4c004c000c000c00 target 3 :=
  prove_lowU true false 0x4c004c000c000c00 target 0x4000400004000c00 [27, 42, 43, 58, 59] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_4c004c004c004c00_6_0 : List Nat := [0x808800c2104105, 0xd1e0800861840, 0x1a2006186321820, 0xe840206082080, 0x18918e8402c81a1, 0x8208e8648402c8, 0x3a10083c0822800, 0x19018608c0c2840, 0x30e8402c8041341, 0xf8000228a2009, 0x1041050008002e0, 0x840182190089082, 0x8e3cb20002000d, 0x20104d046182086, 0x20104d04a30e3cb, 0x80014502192100b, 0x20009880000205, 0x870872022020a1, 0x30e3071c2087]
def trace_4c004c004c004c00_6 : List Nat := trace_4c004c004c004c00_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c004c004c004c00_6 : LowU true 0x4c004c004c004c00 target 6 :=
  prove_lowU_T true false 0x4c004c004c004c00 target 0x4000400044000c00 [14, 27, 42, 43, 58, 59] [0x4000, 0x8000000, 0x40000000000, 0x80000000000, 0x400000000000000, 0x800000000000000] [0x4c0044004c004400, 0x4400440044004400, 0x440044004c004c00, 0x4c004c004c00, 0x4c0000004c004c00, 0x4c004c00, 0x4c0000004c00, 0x4c0040004c004000, 0x80008004c004c00, 0x400040004c004c00, 0xc004c000c004c00, 0x4800480048004800, 0x8004c0008004c00, 0x40004c0040004c00, 0xc000c000c000c00, 0x4c004c000c000c00] [5, 4, 5, 5, 5, 3, 3, 4, 4, 4, 4, 4, 4, 4, 2, 3] 5 trace_4c004c004c004c00_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c0044004c004400_5⟩, ⟨⟨by decide, by decide, by decide, f_4400440044004400_4⟩, ⟨⟨by decide, by decide, by decide, f_440044004c004c00_5⟩, ⟨⟨by decide, by decide, by decide, f_4c004c004c00_5⟩, ⟨⟨by decide, by decide, by decide, f_4c0000004c004c00_5⟩, ⟨⟨by decide, by decide, by decide, f_4c004c00_3⟩, ⟨⟨by decide, by decide, by decide, f_4c0000004c00_3⟩, ⟨⟨by decide, by decide, by decide, f_4c0040004c004000_4⟩, ⟨⟨by decide, by decide, by decide, f_80008004c004c00_4⟩, ⟨⟨by decide, by decide, by decide, f_400040004c004c00_4⟩, ⟨⟨by decide, by decide, by decide, f_c004c000c004c00_4⟩, ⟨⟨by decide, by decide, by decide, f_4800480048004800_4⟩, ⟨⟨by decide, by decide, by decide, f_8004c0008004c00_4⟩, ⟨⟨by decide, by decide, by decide, f_40004c0040004c00_4⟩, ⟨⟨by decide, by decide, by decide, f_c000c000c000c00_2⟩, ⟨⟨by decide, by decide, by decide, f_4c004c000c000c00_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5f005f004c004c00_7 : LowU true 0x5f005f004c004c00 target 7 :=
  prove_lowU true false 0x5f005f004c004c00 target 0x5100530044000c00 [14, 27, 42, 43, 57, 58, 59] [0x4c004c004c004c00] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c004c004c004c00_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c4c004c4c4c00_7 : LowU true 0x4c4c4c004c4c4c00 target 7 :=
  prove_lowU true true 0x4c4c4c004c4c4c00 target 0xc4c0c0008404000 [10, 11, 18, 19, 26, 30, 46, 62] [0x4c004c004c004c00] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c004c004c004c00_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_770000004400_5 : LowU true 0x770000004400 target 5 :=
  prove_lowU true false 0x770000004400 target 0x530000000400 [14, 42, 45] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555550044444400_6 : LowU true 0x5555550044444400 target 6 :=
  prove_lowU true false 0x5555550044444400 target 0x5111510044040400 [14, 22, 42, 50, 54, 58] [0x4444440044444400] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444440044444400_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
