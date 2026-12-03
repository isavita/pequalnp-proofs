import RowSlice0021

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888c0c0_3 : LowU true 0x8888c0c0 target 3 :=
  prove_lowU true true 0x8888c0c0 target 0x88804040 [7, 15, 19] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccccc0c0_6 : LowU true 0xccccc0c0 target 6 :=
  prove_lowU true false 0xccccc0c0 target 0x440c8080 [6, 14, 22, 23, 27, 31] [0xc0ccc0c0, 0xccccc000, 0xc0c0c0c0, 0xc4c4c0c0, 0xc8c8c0c0, 0xcc44c040, 0xcccc00c0, 0xcc88c080, 0xcccc0000, 0x4c4c4040, 0xcccc8080, 0xc0cc0c0, 0xcc0cc000, 0x4444c0c0, 0x8888c0c0] [5, 5, 4, 5, 5, 5, 5, 5, 3, 4, 4, 4, 4, 3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0ccc0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_ccccc000_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_c4c4c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_c8c8c0c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cc44c040_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc00c0_5⟩, ⟨⟨by decide, by decide, by decide, f_cc88c080_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc0000_3⟩, ⟨⟨by decide, by decide, by decide, f_4c4c4040_4⟩, ⟨⟨by decide, by decide, by decide, f_cccc8080_4⟩, ⟨⟨by decide, by decide, by decide, f_c0cc0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_cc0cc000_4⟩, ⟨⟨by decide, by decide, by decide, f_4444c0c0_3⟩, ⟨⟨by decide, by decide, by decide, f_8888c0c0_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400c0004444c0c0_6 : LowU true 0x4400c0004444c0c0 target 6 :=
  prove_lowU true false 0x4400c0004444c0c0 target 0x4000400044048080 [6, 14, 22, 47, 58] [0x4400c0004400c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400c0004400c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000c000c0c0c000_5 : LowU true 0xc000c000c0c0c000 target 5 :=
  prove_lowU true true 0xc000c000c0c0c000 target 0x8000800080c04000 [15, 30, 46, 62] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c000c000c0c0c0c0_5 : LowU true 0xc000c000c0c0c0c0 target 5 :=
  prove_lowU true true 0xc000c000c0c0c0c0 target 0x8000800080c04040 [7, 15, 30, 46, 62] [0xc000c000c0c0c000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000c0c0c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00c0000c0cc0c0_6 : LowU true 0xc00c0000c0cc0c0 target 6 :=
  prove_lowU true false 0xc00c0000c0cc0c0 target 0x4000040c8080 [6, 14, 27, 47, 58, 59] [0xc00c0000c00c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c00c0000c00c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000cccc0000_5 : LowU true 0xcc000000cccc0000 target 5 :=
  prove_lowU true true 0xcc000000cccc0000 target 0x8c00000088c00000 [18, 19, 26, 30, 62] [0x44000000cccc0000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44000000cccc0000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000000c0c0000_2 : LowU true 0xc0000000c0c0000 target 2 :=
  prove_lowU true false 0xc0000000c0c0000 target 0x40c0000 [27, 58, 59] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_4c0000004c4c0000_5_0 : List Nat := [0x102123002040800, 0x8400a0004800, 0x20022020002, 0x800102021002060, 0x8800400010a0004, 0xa0004104062001, 0x20120002084840, 0x820003121003820, 0x8000820800010a0, 0x41041021800840, 0x30c3001880042, 0x63001040001060, 0xa00010c1880, 0x40020021000020, 0x81880]
def trace_4c0000004c4c0000_5 : List Nat := trace_4c0000004c4c0000_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c0000004c4c0000_5 : LowU true 0x4c0000004c4c0000 target 5 :=
  prove_lowU_T true false 0x4c0000004c4c0000 target 0x40000000440c0000 [22, 27, 58, 59] [0x400000, 0x8000000, 0x400000000000000, 0x800000000000000] [0x4c4c0000, 0x4400000044440000, 0xc0000000c0c0000, 0x4c0000004c000000] [3, 3, 2, 2] 4 trace_4c0000004c4c0000_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c4c0000_3⟩, ⟨⟨by decide, by decide, by decide, f_4400000044440000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0000000c0c0000_2⟩, ⟨⟨by decide, by decide, by decide, f_4c0000004c000000_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4c0040004c4c4040_6 : LowU true 0x4c0040004c4c4040 target 6 :=
  prove_lowU true false 0x4c0040004c4c4040 target 0x40004000440c0000 [6, 14, 22, 27, 58, 59] [0x4c0000004c4c0000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4c0000004c4c0000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44444040_2 : LowU true 0x44444040 target 2 :=
  prove_lowU true false 0x44444040 target 0x44040000 [6, 14, 22] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4000400040404040_2 : LowU true 0x4000400040404040 target 2 :=
  prove_lowU true false 0x4000400040404040 target 0x4000400040000000 [6, 14, 22] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_4400400044444040_5_0 : List Nat := [0x800042002800, 0x62022000022001, 0xe3003800060003, 0x20001040001800, 0x8c3800123800060, 0x21038008e38c0, 0x81081082080820, 0x61021001002880, 0x800104123022004, 0x82081000060004, 0x10e1001102880, 0xc3040001041021, 0x438c00e1003800, 0x230e20048e1001, 0x600040e10238e3, 0x20002000080, 0x61021021]
def trace_4400400044444040_5 : List Nat := trace_4400400044444040_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400400044444040_5 : LowU true 0x4400400044444040 target 5 :=
  prove_lowU_T true false 0x4400400044444040 target 0x4000400044040000 [6, 14, 22, 58] [0x40, 0x4000, 0x400000, 0x400000000000000] [0x4400000044440000, 0x4400400044004000, 0x44444040, 0x4000400040404040] [3, 3, 2, 2] 4 trace_4400400044444040_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400000044440000_3⟩, ⟨⟨by decide, by decide, by decide, f_4400400044004000_3⟩, ⟨⟨by decide, by decide, by decide, f_44444040_2⟩, ⟨⟨by decide, by decide, by decide, f_4000400040404040_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400400044cc40c0_6 : LowU true 0x4400400044cc40c0 target 6 :=
  prove_lowU true false 0x4400400044cc40c0 target 0x40004000440c0080 [6, 14, 22, 23, 58] [0x4400400044444040] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400400044444040_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c00044444040_6 : LowU true 0xcc00c00044444040 target 6 :=
  prove_lowU true true 0xcc00c00044444040 target 0x8c00800000404040 [18, 26, 30, 46, 62] [0x4400400044444040] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400400044444040_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0000000c0c0_3 : LowU true 0xc0000000c0c0 target 3 :=
  prove_lowU true false 0xc0000000c0c0 target 0x400000008080 [6, 14, 47] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8800c0008888c0c0_5 : LowU true 0x8800c0008888c0c0 target 5 :=
  prove_lowU true true 0x8800c0008888c0c0 target 0x8800800088804040 [7, 15, 19, 46] [0xc0000000c0c0] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c0c0_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
