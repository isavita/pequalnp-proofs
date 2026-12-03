import RowSlice0115

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_e0eeeee00000000_6_0 : List Nat := [0x2a282000104604b, 0x1ca240880260800, 0x10a10b04110128d, 0x830a000210d10a, 0x3408008a0005083, 0x40001104108000, 0x341046044244101, 0x88004308508a249, 0x10d041101880041, 0x8a20080c2142109, 0x104200008022022, 0x36000b041880044, 0x8d34a34104604d, 0x20208b000043085, 0xa000208d34a342, 0x80080084010d10d, 0x1018801c71c104c, 0xc214210d10d041, 0x48c00411012a2, 0x24924000124b249, 0x24d34934924d880, 0x47082302102082, 0x24d041181000101, 0x850a20071c7349, 0x1c4104800083083, 0x1071420c20c2142, 0x108121004244800, 0x482e236000d000, 0x8228008a0800000, 0x10d34a3628a2008, 0x4108d109020004, 0x40c2142107104, 0x20820000120b208, 0x20d34834924d880, 0x47082102109104, 0xc21421041c4101, 0xc21421071420c2, 0x71420c2]
def trace_e0eeeee00000000_6 : List Nat := trace_e0eeeee00000000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_e0eeeee00000000_6 : LowU true 0xe0eeeee00000000 target 6 :=
  prove_lowU_T true true 0xe0eeeee00000000 target 0xe0cacec00000000 [33, 41, 46, 49] [0x200000000, 0x20000000000, 0x400000000000, 0x2000000000000] [0xe0eee0000000000, 0xe00ee0000000000, 0xe04ee4400000000, 0xeeee00000000, 0xe02ee2200000000, 0xe00eee000000000, 0x606666600000000, 0xa0aaaaa00000000, 0x202222200000000, 0x202e2e200000000, 0xe0ee0e000000000, 0x40e44ee00000000, 0xe0e444400000000] [5, 4, 5, 4, 5, 5, 5, 3, 2, 4, 4, 3, 3] 5 trace_e0eeeee00000000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_e0eee0000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_e00ee0000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_e04ee4400000000_5⟩, ⟨⟨by decide, by decide, by decide, f_eeee00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_e02ee2200000000_5⟩, ⟨⟨by decide, by decide, by decide, f_e00eee000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_606666600000000_5⟩, ⟨⟨by decide, by decide, by decide, f_a0aaaaa00000000_3⟩, ⟨⟨by decide, by decide, by decide, f_202222200000000_2⟩, ⟨⟨by decide, by decide, by decide, f_202e2e200000000_4⟩, ⟨⟨by decide, by decide, by decide, f_e0ee0e000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_40e44ee00000000_3⟩, ⟨⟨by decide, by decide, by decide, f_e0e444400000000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c44000c0c4400_5 : LowU true 0xc0c44000c0c4400 target 5 :=
  prove_lowU true true 0xc0c44000c0c4400 target 0xc0c040008004000 [10, 18, 19, 26, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0844000c084400_5 : LowU true 0xc0844000c084400 target 5 :=
  prove_lowU true true 0xc0844000c084400 target 0xc08040008004000 [10, 19, 26, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c44440c004400_5 : LowU true 0xc0c44440c004400 target 5 :=
  prove_lowU true true 0xc0c44440c004400 target 0xc0c044408004000 [10, 26, 46] [0x444400004400] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0044400c004440_5 : LowU true 0xc0044400c004440 target 5 :=
  prove_lowU true true 0xc0044400c004440 target 0xc00044008004040 [10, 26, 46] [0x444000004440] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444000004440_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0044000c0c4444_5 : LowU true 0xc0044000c0c4444 target 5 :=
  prove_lowU true false 0xc0044000c0c4444 target 0x4000040c0404 [6, 14, 27, 42, 58, 59] [0xc0044000c004400] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0044000c004400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40400c0c4444_4 : LowU true 0x40400c0c4444 target 4 :=
  prove_lowU true false 0x40400c0c4444 target 0x4000040c0404 [6, 14, 27, 38] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c44440c0c0000_4 : LowU true 0xc0c44440c0c0000 target 4 :=
  prove_lowU true true 0xc0c44440c0c0000 target 0xc0c044408000000 [18, 19, 26, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c444408080000_3 : LowU true 0xc0c444408080000 target 3 :=
  prove_lowU true true 0xc0c444408080000 target 0xc0c044408000000 [19, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_80800000c0c4444_3 : LowU true 0x80800000c0c4444 target 3 :=
  prove_lowU true false 0x80800000c0c4444 target 0x40c0404 [6, 14, 27, 51, 59] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
