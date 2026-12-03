import RowSlice0122

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc4444_4 : LowU true 0xcccc4444 target 4 :=
  prove_lowU true false 0xcccc4444 target 0x440c0404 [6, 14, 22, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc004400c0c04040_4 : LowU true 0xcc004400c0c04040 target 4 :=
  prove_lowU true true 0xcc004400c0c04040 target 0x8c00040080c04040 [30, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00440000004444_4 : LowU true 0xcc00440000004444 target 4 :=
  prove_lowU true true 0xcc00440000004444 target 0x8c00040000004040 [2, 10, 46, 62] [0x440000004444] [3] 3
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004444_3⟩, True.intro⟩ (by decide +kernel)

def trace_cc00440000cc0044_4_0 : List Nat := [0x8008208008e38c0, 0x8a38808e0800823, 0x800823800800800, 0x8008008a3880880, 0x840880800823800, 0x8008c0800800800, 0x800800880800800, 0x800800800840840, 0x8408008008808c0]
def trace_cc00440000cc0044_4 : List Nat := trace_cc00440000cc0044_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00440000cc0044_4 : LowU true 0xcc00440000cc0044 target 4 :=
  prove_lowU_T true true 0xcc00440000cc0044 target 0x8c00040000c00040 [2, 18, 19, 46, 62] [0x4, 0x40000, 0x80000, 0x400000000000, 0x4000000000000000] [] [] 3 trace_cc00440000cc0044_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)

def trace_cc004400cccc4444_7_0 : List Nat := [0x10b940101001800, 0x8402e32e000b10b, 0x1032e30030cb94b, 0x9869801041a0006, 0xc68c01a01a0006, 0x821c21020860c3, 0x100001043922002, 0x8000269a5004144, 0x20821a3002082, 0x860c39801891a4, 0x821c10410a3002, 0x8001a01a0024002, 0x9401458c0240826, 0x8c01a50030e4006, 0x410a30020860c3, 0x1a00240020821c1, 0x30c30e78c01a6, 0x8c58c00820c31a4, 0x20821c1041085, 0x440411010c3920, 0x9418000418c1800, 0x1010c1880043041, 0x101021004106840, 0x101005800084141, 0x68401a5000001, 0x460c32868401a0, 0xe0008082085041, 0x106840125021003, 0x821460c3286104, 0x1c20860c3980202, 0x8401a61a60060c3, 0x820860c3286846, 0x9a50041040e4880, 0xa1009063001026, 0x1a4002082184082, 0x1020860c39c0189, 0x1a00240020821c2, 0x9400408668401a1, 0x184225004263001, 0xe70069400c3900, 0x82087084082183, 0x9e7006986800900, 0x830c69000c30c3, 0x9220020821c2102, 0xc3]
def trace_cc004400cccc4444_7 : List Nat := trace_cc004400cccc4444_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc004400cccc4444_7 : LowU true 0xcc004400cccc4444 target 7 :=
  prove_lowU_T true true 0xcc004400cccc4444 target 0x8c00040088c04040 [2, 10, 18, 19, 26, 30, 46, 62] [0x4, 0x400, 0x40000, 0x80000, 0x4000000, 0x40000000, 0x400000000000, 0x4000000000000000] [0xcc004400cc004400, 0xc0004400c0c04444, 0x4400440044444444, 0xcc000000cccc0000, 0x440000004444, 0xcccc4444, 0x8800440088884444, 0xc0044000c0c4444, 0xcc004400c0c04040, 0xcc00440000004444, 0xcc00440000cc0044] [5, 6, 5, 5, 3, 4, 5, 5, 4, 4, 4] 6 trace_cc004400cccc4444_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc004400cc004400_5⟩, ⟨⟨by decide, by decide, by decide, f_c0004400c0c04444_6⟩, ⟨⟨by decide, by decide, by decide, f_4400440044444444_5⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cccc0000_5⟩, ⟨⟨by decide, by decide, by decide, f_440000004444_3⟩, ⟨⟨by decide, by decide, by decide, f_cccc4444_4⟩, ⟨⟨by decide, by decide, by decide, f_8800440088884444_5⟩, ⟨⟨by decide, by decide, by decide, f_c0044000c0c4444_5⟩, ⟨⟨by decide, by decide, by decide, f_cc004400c0c04040_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00440000004444_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00440000cc0044_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0005500c0004400_6 : LowU true 0xf0005500c0004400 target 6 :=
  prove_lowU true false 0xf0005500c0004400 target 0x5000510040000400 [14, 31, 42, 61, 63] [0xc0004400c0004400] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0004400c0004400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5500440044004400_5 : LowU true 0x5500440044004400 target 5 :=
  prove_lowU true false 0x5500440044004400 target 0x5100400044000400 [14, 42, 58] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5500550044004400_5 : LowU true 0x5500550044004400 target 5 :=
  prove_lowU true false 0x5500550044004400 target 0x5100510044000400 [14, 42, 58] [0x5500440044004400] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5500440044004400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000cccc0000_6 : LowU true 0xff000000cccc0000 target 6 :=
  prove_lowU true true 0xff000000cccc0000 target 0xae00000088c00000 [18, 19, 26, 30, 56, 60, 62] [0x55000000cccc0000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_55000000cccc0000_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff0000cccc0000_6 : LowU true 0xff0000cccc0000 target 6 :=
  prove_lowU true true 0xff0000cccc0000 target 0xec000088c00000 [18, 19, 26, 30, 48, 49, 52] [0xfa0000c8c80000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fa0000c8c80000_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
