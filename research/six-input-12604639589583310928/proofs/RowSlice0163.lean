import RowSlice0162

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0cc0000c0cc_5 : LowU true 0xc0cc0000c0cc target 5 :=
  prove_lowU true true 0xc0cc0000c0cc target 0x80cc00004040 [2, 3, 7, 15, 46] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44cc000044cc_5 : LowU true 0x44cc000044cc target 5 :=
  prove_lowU true true 0x44cc000044cc target 0x4cc00004040 [2, 3, 7, 10, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0440000c044_5 : LowU true 0xc0440000c044 target 5 :=
  prove_lowU true true 0xc0440000c044 target 0x804400004040 [2, 15, 46] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc440000cc44_5 : LowU true 0xcc440000cc44 target 5 :=
  prove_lowU true true 0xcc440000cc44 target 0x8c4400004040 [2, 10, 11, 15, 46] [0xc0440000c044] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0440000c044_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44c0000044c0_5 : LowU true 0x44c0000044c0 target 5 :=
  prove_lowU true true 0x44c0000044c0 target 0x4c000004040 [7, 10, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccc00000ccc0_5 : LowU true 0xccc00000ccc0 target 5 :=
  prove_lowU true true 0xccc00000ccc0 target 0x8cc000004040 [7, 10, 11, 15, 46] [0x44c0000044c0] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44c0000044c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc000000cc00_4 : LowU true 0xcc000000cc00 target 4 :=
  prove_lowU true false 0xcc000000cc00 target 0x400000008c00 [14, 42, 43, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4455440000004400_5 : LowU true 0x4455440000004400 target 5 :=
  prove_lowU true false 0x4455440000004400 target 0x4011400000000400 [14, 42, 50, 54, 58] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0f0c0000000c000_5 : LowU true 0xc0f0c0000000c000 target 5 :=
  prove_lowU true true 0xc0f0c0000000c000 target 0x80e0800000004000 [15, 46, 52, 62] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc440000004400_5 : LowU true 0xcccc440000004400 target 5 :=
  prove_lowU true true 0xcccc440000004400 target 0x8ccc040000004000 [10, 46, 62] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccccc000000cc00_5 : LowU true 0xcccccc000000cc00 target 5 :=
  prove_lowU true true 0xcccccc000000cc00 target 0x8ccc8c0000004000 [10, 11, 15, 46, 62] [0xcccc440000004400] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc440000004400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccff000000000000_4 : LowU true 0xccff000000000000 target 4 :=
  prove_lowU true true 0xccff000000000000 target 0x8cec000000000000 [48, 49, 52, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_ccffcc000000cc00_7_0 : List Nat := [0x440418a0001000, 0xe38000c3820003, 0x20820a38400c3, 0x430610010828a0, 0x420620010810c1, 0x400820e4002083, 0x143160003045880, 0x141085880082143, 0xe38c00e08000c1, 0x8a20020828e3003, 0x810c10c1940042, 0x9000820c2066001, 0x3040800041083, 0x800082143143160, 0x3041001900085, 0x8800828c00e3020, 0x1820a30038c0183, 0xc1900064002083, 0xc20640010810c1, 0x30e38c00c6800, 0xc21a20020828e3, 0x3041083900082, 0xc30c58000c3820, 0x8a0002082085840, 0x900041041900082, 0x9000420430410c1, 0x410c1940041081, 0xc1081980042043, 0x2083900082]
def trace_ccffcc000000cc00_7 : List Nat := trace_ccffcc000000cc00_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccffcc000000cc00_7 : LowU true 0xccffcc000000cc00 target 7 :=
  prove_lowU_T true true 0xccffcc000000cc00 target 0x8cec8c0000004000 [10, 11, 15, 46, 48, 49, 52, 62] [0x400, 0x800, 0x8000, 0x400000000000, 0x1000000000000, 0x2000000000000, 0x10000000000000, 0x4000000000000000] [0xcc000000cc00, 0x4455440000004400, 0xc0f0c0000000c000, 0xcccccc000000cc00, 0xccff000000000000, 0xff000000000000] [4, 5, 5, 5, 4, 2] 6 trace_ccffcc000000cc00_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc000000cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_4455440000004400_5⟩, ⟨⟨by decide, by decide, by decide, f_c0f0c0000000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_cccccc000000cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_ccff000000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_ff000000000000_2⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55444400004444_5 : LowU true 0x55444400004444 target 5 :=
  prove_lowU true true 0x55444400004444 target 0x44044400004040 [2, 10, 46, 48, 52] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5555444400004444_5 : LowU true 0x5555444400004444 target 5 :=
  prove_lowU true false 0x5555444400004444 target 0x5111400000000404 [6, 14, 34, 38, 42, 50, 54, 58] [0x55444400004444] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_55444400004444_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_5500440000004400_4 : LowU true 0x5500440000004400 target 4 :=
  prove_lowU true false 0x5500440000004400 target 0x5100400000000400 [14, 42, 58] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f000c0000000c0_3 : LowU true 0xf000c0000000c0 target 3 :=
  prove_lowU true true 0xf000c0000000c0 target 0xe000c000000040 [7, 52] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50f0000000000000_2 : LowU true 0x50f0000000000000 target 2 :=
  prove_lowU true false 0x50f0000000000000 target 0x5010000000000000 [53, 54, 55] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
