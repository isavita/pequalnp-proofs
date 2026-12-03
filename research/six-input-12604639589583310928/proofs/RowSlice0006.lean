import RowSlice0005

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_ee000000cc00_6_0 : List Nat := [0x21820004804800, 0x880100020020004, 0x1060021020001, 0x418c0060001040, 0x103041083041103, 0x800101100022001, 0x8c0840041800840, 0x41800043041, 0x8c0840041120004, 0x880063001041101, 0x880044041800000, 0x3041900043041, 0x820800121121021, 0x1030410a3021000, 0xe1021000022001, 0x8c0041800840041, 0x1410410000410c1, 0x41044063021001, 0x8001000220018c0, 0x41800044041044, 0x100001060001840, 0x21023021005101, 0x21003041081023, 0x101044800044041, 0x8a0021000041800, 0x43840840020020, 0x823001060021001, 0x41060800862840, 0x1011448001008c0, 0x43041081104800, 0x62880043041081, 0x840804800023001, 0x42800101120000, 0x418800440410c1, 0x840863001060003, 0x800121000800844, 0x438400c1042044, 0x823001060021001, 0x21001041820001, 0x41045800800840, 0x8c0041060800, 0x41041160020021, 0x1041060800041, 0x820800184840023, 0x18c0045804800, 0x410410461a0006, 0x1041840041]
def trace_ee000000cc00_6 : List Nat := trace_ee000000cc00_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ee000000cc00_6 : LowU true 0xee000000cc00 target 6 :=
  prove_lowU_T true false 0xee000000cc00 target 0x420000008c00 [14, 42, 43, 45, 47] [0x4000, 0x40000000000, 0x80000000000, 0x200000000000, 0x800000000000] [0x440000004400, 0xee0000004400, 0x44000000cc00, 0xee0000000000, 0xaa000000cc00, 0xaa0000008800] [3, 5, 4, 3, 4, 2] 5 trace_ee000000cc00_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, ⟨⟨by decide, by decide, by decide, f_ee0000004400_5⟩, ⟨⟨by decide, by decide, by decide, f_44000000cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_ee0000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_aa000000cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_aa0000008800_2⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400c0004400c000_5 : LowU true 0x4400c0004400c000 target 5 :=
  prove_lowU true false 0x4400c0004400c000 target 0x4000400044008000 [14, 47, 58] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c000c000c000_5 : LowU true 0xcc00c000c000c000 target 5 :=
  prove_lowU true true 0xcc00c000c000c000 target 0x8c00800080004000 [15, 30, 46, 62] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44004000cc00c000_5 : LowU true 0x44004000cc00c000 target 5 :=
  prove_lowU true false 0x44004000cc00c000 target 0x4000400044008000 [14, 27, 31, 58] [0x40004000c000c000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_40004000c000c000_4⟩, True.intro⟩ (by decide +kernel)

def trace_c00c0000c00c000_5_0 : List Nat := [0x820001041062840, 0x21000822800041, 0x20021001060, 0x1840060020022, 0x800800840021820, 0x1000061001800, 0x862840880060, 0x20020001061020, 0x820001840060021, 0x62001800840020, 0x800880061001800, 0x41841840041801]
def trace_c00c0000c00c000_5 : List Nat := trace_c00c0000c00c000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00c0000c00c000_5 : LowU true 0xc00c0000c00c000 target 5 :=
  prove_lowU_T true true 0xc00c0000c00c000 target 0xc00800008004000 [15, 26, 46] [0x8000, 0x4000000, 0x400000000000] [0xc0000000c000] [3] 4 trace_c00c0000c00c000_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400400044004000_3 : LowU true 0x4400400044004000 target 3 :=
  prove_lowU true false 0x4400400044004000 target 0x4000400044000000 [14, 58] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c000_3 : LowU true 0xcc00c000 target 3 :=
  prove_lowU true false 0xcc00c000 target 0x44008000 [14, 27, 31] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
