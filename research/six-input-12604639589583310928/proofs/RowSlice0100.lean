import RowSlice0099

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8080c0008080c000_4 : LowU true 0x8080c0008080c000 target 4 :=
  prove_lowU true true 0x8080c0008080c000 target 0x8080800080804000 [15, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888cc0008080c00_4 : LowU true 0x8888cc0008080c00 target 4 :=
  prove_lowU true true 0x8888cc0008080c00 target 0x88888c0008000000 [10, 11, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_8888cc008888cc00_7_0 : List Nat := [0x8c0081041064840, 0x4088008104a040, 0x420412c30e0003, 0x4a1a3006181041, 0x800900043043042, 0xe18200030478c0, 0x2a30061812c2043, 0x430430419001a3, 0x420410411c1101, 0x282041281023002, 0x8c08e08001c2041, 0x8c01863208008e3, 0x430430432068ca, 0x920006181041043, 0x44880041346020, 0x41840000062001, 0x47041081063002, 0xc1341348181186, 0xc10c13413410c1, 0x20618110104a041, 0x6102200104d000, 0x43043148145081, 0x2410c10c18c004c, 0x2061c1101043043, 0x81041064840000, 0x840043043148145, 0x418c18c0041301, 0x432410c10c1041, 0x1c1101043]
def trace_8888cc008888cc00_7 : List Nat := trace_8888cc008888cc00_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888cc008888cc00_7 : LowU true 0x8888cc008888cc00 target 7 :=
  prove_lowU_T true true 0x8888cc008888cc00 target 0x88888c0088804000 [10, 11, 15, 19, 46] [0x400, 0x800, 0x8000, 0x80000, 0x400000000000] [0x440000004400, 0x44008888cc00, 0x8888c0008888c000, 0x808cc000808cc00, 0x8800cc008800cc00, 0x8080c0008888cc00, 0x8088c0008088c000, 0x8888440088884400, 0x88cc000088cc00, 0x8888cc00, 0x8800008888cc00, 0x8080c0008080c000, 0x8888cc0008080c00] [3, 6, 6, 6, 5, 6, 5, 5, 5, 4, 5, 4, 4] 6 trace_8888cc008888cc00_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, ⟨⟨by decide, by decide, by decide, f_44008888cc00_6⟩, ⟨⟨by decide, by decide, by decide, f_8888c0008888c000_6⟩, ⟨⟨by decide, by decide, by decide, f_808cc000808cc00_6⟩, ⟨⟨by decide, by decide, by decide, f_8800cc008800cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_8080c0008888cc00_6⟩, ⟨⟨by decide, by decide, by decide, f_8088c0008088c000_5⟩, ⟨⟨by decide, by decide, by decide, f_8888440088884400_5⟩, ⟨⟨by decide, by decide, by decide, f_88cc000088cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_8888cc00_4⟩, ⟨⟨by decide, by decide, by decide, f_8800008888cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_8080c0008080c000_4⟩, ⟨⟨by decide, by decide, by decide, f_8888cc0008080c00_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444008844cc_6 : LowU true 0x4444008844cc target 6 :=
  prove_lowU true false 0x4444008844cc target 0x40000008048c [6, 14, 23, 34, 38, 42] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44448800cc00_6 : LowU true 0x44448800cc00 target 6 :=
  prove_lowU true true 0x44448800cc00 target 0x44488004000 [10, 11, 15, 46] [0x44008800cc00] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44008800cc00_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44048808cc0c_6 : LowU true 0x44048808cc0c target 6 :=
  prove_lowU true false 0x44048808cc0c target 0x400000088c0c [14, 27, 31, 34, 42] [0x44008800cc00] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44008800cc00_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44408880ccc0_6 : LowU true 0x44408880ccc0 target 6 :=
  prove_lowU true true 0x44408880ccc0 target 0x44088804040 [7, 10, 11, 15, 46] [0x44008800cc00] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44008800cc00_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44448080c4c4_6 : LowU true 0x44448080c4c4 target 6 :=
  prove_lowU true true 0x44448080c4c4 target 0x44480804040 [2, 7, 10, 15, 46] [0x444400004444] [4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_444400000044_3 : LowU true 0x444400000044 target 3 :=
  prove_lowU true true 0x444400000044 target 0x44400000040 [2, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444008800cc_5 : LowU true 0x4444008800cc target 5 :=
  prove_lowU true false 0x4444008800cc target 0x40000008008c [6, 23, 34, 38, 42] [0x444400000044] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400000044_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888cccc_4 : LowU true 0x8888cccc target 4 :=
  prove_lowU true false 0x8888cccc target 0x88c8c [6, 14, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8880ccc_4 : LowU true 0x8880ccc target 4 :=
  prove_lowU true false 0x8880ccc target 0x80c8c [6, 23, 27] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44408880ccc_5 : LowU true 0x44408880ccc target 5 :=
  prove_lowU true false 0x44408880ccc target 0x80c8c [6, 23, 27, 34, 38, 42] [0x8880ccc] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_8880ccc_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40408080c0c0_3 : LowU true 0x40408080c0c0 target 3 :=
  prove_lowU true true 0x40408080c0c0 target 0x4080804040 [7, 15, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40400000c0c0_2 : LowU true 0x40400000c0c0 target 2 :=
  prove_lowU true false 0x40400000c0c0 target 0x400000008080 [6, 14, 38] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
