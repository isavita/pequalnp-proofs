import RowSlice0012

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_ffffff0088888800_8_0 : List Nat := [0x1081042060001, 0x60001141045062, 0x840061060001060, 0xa1000060001101, 0xa0002802800085, 0x21021028c00a1, 0x2028000870870a0, 0x8858801640a0002, 0x1059c012c162005, 0x147147162005105, 0x128162005205880, 0x1c41299001238c0, 0x71ec8401e0800, 0x860008820024861, 0x1030c3124820008, 0x850a10010430c3, 0xa00020a00a0002, 0x1020840a30020a1, 0x1420460400a5002, 0x126162005885880, 0x1660051051058c0, 0x1c5185840147147, 0x104a640048e3004, 0x840060001026007, 0x182840a40162005, 0xc31030c3107800, 0x1e58c01c6082083, 0x820006186861007, 0x830c31030c3106, 0x8801421c2800082, 0x105b05880145885, 0xa401441441059c0, 0x1051c5880145b05, 0x104a640041238c0, 0x9aa9801c7962004, 0x8000a1001800040, 0x40005880161002, 0x28000a1001800, 0x51c49c08c0121, 0xc30c41c51451e6, 0x51459c0123004, 0x1030c31071e6025, 0x269630250030c3, 0xa0002840060001, 0xc7b00162005840, 0xc30c41ea0040c3, 0x30c31071ea880]
def trace_ffffff0088888800_8 : List Nat := trace_ffffff0088888800_8_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffff0088888800_8 : LowU true 0xffffff0088888800 target 8 :=
  prove_lowU_T true true 0xffffff0088888800 target 0xaeecac0088800000 [11, 15, 19, 40, 41, 44, 46, 48, 49, 52, 56, 60, 62] [0x800, 0x8000, 0x80000, 0x10000000000, 0x20000000000, 0x100000000000, 0x400000000000, 0x1000000000000, 0x2000000000000, 0x10000000000000, 0x100000000000000, 0x1000000000000000, 0x4000000000000000] [0xffffff0000000000, 0xffff000088880000, 0x7777770000000000, 0xcccccc0088888800, 0xff00ff0088008800, 0xff0000008800, 0xaaaaaa0088888800, 0x88888800] [6, 6, 6, 6, 6, 4, 5, 2] 7 trace_ffffff0088888800_8
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffffff0000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_ffff000088880000_6⟩, ⟨⟨by decide, by decide, by decide, f_7777770000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_cccccc0088888800_6⟩, ⟨⟨by decide, by decide, by decide, f_ff00ff0088008800_6⟩, ⟨⟨by decide, by decide, by decide, f_ff0000008800_4⟩, ⟨⟨by decide, by decide, by decide, f_aaaaaa0088888800_5⟩, ⟨⟨by decide, by decide, by decide, f_88888800_2⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55000000cccc0000_6 : LowU true 0x55000000cccc0000 target 6 :=
  prove_lowU true false 0x55000000cccc0000 target 0x51000000440c0000 [22, 23, 27, 31, 58] [0x44000000cccc0000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44000000cccc0000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c0000_3 : LowU true 0x4c4c0000 target 3 :=
  prove_lowU true false 0x4c4c0000 target 0x440c0000 [22, 27] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40400000c0c0000_2 : LowU true 0x40400000c0c0000 target 2 :=
  prove_lowU true false 0x40400000c0c0000 target 0x40c0000 [27, 50, 58] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_444400004c4c0000_5_0 : List Nat := [0x61001081880, 0x8800a40028800a4, 0x8009000420c20c2, 0x840800900800840, 0x60021061001800, 0xa20028000a2000, 0x800083083084, 0x800104800800840, 0x8828000a40a2001, 0x209200020c20c2, 0x820004921004820, 0x20]
def trace_444400004c4c0000_5 : List Nat := trace_444400004c4c0000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444400004c4c0000_5 : LowU true 0x444400004c4c0000 target 5 :=
  prove_lowU_T true false 0x444400004c4c0000 target 0x40000000440c0000 [22, 27, 50, 54, 58] [0x400000, 0x8000000, 0x4000000000000, 0x40000000000000, 0x400000000000000] [0x4444000044440000, 0x4c4c0000, 0x444400000c0c0000, 0x40400000c0c0000] [3, 3, 4, 2] 4 trace_444400004c4c0000_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000044440000_3⟩, ⟨⟨by decide, by decide, by decide, f_4c4c0000_3⟩, ⟨⟨by decide, by decide, by decide, f_444400000c0c0000_4⟩, ⟨⟨by decide, by decide, by decide, f_40400000c0c0000_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c4c00004c4c0000_5 : LowU true 0x4c4c00004c4c0000 target 5 :=
  prove_lowU true true 0x4c4c00004c4c0000 target 0xc4c000008400000 [18, 19, 26, 30, 62] [0x444400004c4c0000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004c4c0000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4477000000000000_4 : LowU true 0x4477000000000000 target 4 :=
  prove_lowU true false 0x4477000000000000 target 0x4013000000000000 [50, 53, 54, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
