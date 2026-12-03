import RowSlice0004

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_cf00cf00c000c000_7_0 : List Nat := [0x45940000042042, 0x147042081081041, 0x801800104284146, 0x650010c1043041, 0x480a1161002080, 0x41041041901840, 0x410c106006000a, 0x1851c1082041082, 0x630620010c1245, 0xc12000650010c1, 0xa1161002081, 0x82805800043048, 0xc1200041041042, 0x410410820a0001, 0x41041]
def trace_cf00cf00c000c000_7 : List Nat := trace_cf00cf00c000c000_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cf00cf00c000c000_7 : LowU true 0xcf00cf00c000c000 target 7 :=
  prove_lowU_T true true 0xcf00cf00c000c000 target 0x8e008c0080004000 [15, 30, 40, 41, 46, 56, 62] [0x8000, 0x40000000, 0x10000000000, 0x20000000000, 0x400000000000, 0x100000000000000, 0x4000000000000000] [0xc000c000, 0x300cf000000c000, 0x45004500c000c000, 0xcc00cc00c000c000, 0xcf000000c000, 0x4500cf004000c000, 0x8a00cf008000c000, 0x8a008a00c000c000, 0xc300c300c000c000, 0xf000f00c000c000] [3, 6, 6, 5, 5, 6, 6, 5, 5, 5] 6 trace_cf00cf00c000c000_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_300cf000000c000_6⟩, ⟨⟨by decide, by decide, by decide, f_45004500c000c000_6⟩, ⟨⟨by decide, by decide, by decide, f_cc00cc00c000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_cf000000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_4500cf004000c000_6⟩, ⟨⟨by decide, by decide, by decide, f_8a00cf008000c000_6⟩, ⟨⟨by decide, by decide, by decide, f_8a008a00c000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_c300c300c000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_f000f00c000c000_5⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

namespace Rowscfcfcf00c0c0c000h8

def floors : List (Nat × Nat) := [(0xcf00cf00c000c000,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cf00cf00c000c000_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xcfcfcf00c0c0c000 target 8 :=
  certifiedFloor 0xcfcfcf00c0c0c000 target 0x8ecc8c0080c04000 7 true (RootEleven.points 0x4103430040008000)
    [[0xc0c0c000, 0xcf000000c000, 0xcf000000c00000, 0x303030000000000, 0xf0f0f0000000000, 0x4545450040404000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowscfcfcf00c0c0c000h8

lemma f_cfcfcf00c0c0c000_8 : LowU true 0xcfcfcf00c0c0c000 target 8 := Rowscfcfcf00c0c0c000h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c04400c0c04400_6 : LowU true 0xc0c04400c0c04400 target 6 :=
  prove_lowU true true 0xc0c04400c0c04400 target 0x80c0040080c04000 [10, 30, 46, 62] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc884400cc884400_6 : LowU true 0xcc884400cc884400 target 6 :=
  prove_lowU true true 0xcc884400cc884400 target 0x8c88040088804000 [10, 19, 26, 30, 46, 62] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400cccc4400_6 : LowU true 0x4400cccc4400 target 6 :=
  prove_lowU true false 0x4400cccc4400 target 0x4000440c0400 [14, 22, 23, 27, 31, 42] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888440088884400_5 : LowU true 0x8888440088884400 target 5 :=
  prove_lowU true true 0x8888440088884400 target 0x8888040088804000 [10, 19, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c04000c0c04000_3 : LowU true 0xc0c04000c0c04000 target 3 :=
  prove_lowU true true 0xc0c04000c0c04000 target 0x80c0000080c04000 [30, 46, 62] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cccc4400cccc4400_7_0 : List Nat := [0x66840101101046, 0xa0000965900041, 0x88042880046041, 0x9802250088c0041, 0x1c11810a5004041, 0x830c50c2062001, 0x88088008c0041, 0x46041189020960, 0x418c0201880900, 0x940101062008900, 0x81880047046042, 0x230010420c3143, 0x41066880225220, 0x181081041940101, 0x810620610011c1, 0x8e10010420c3143, 0x41]
def trace_cccc4400cccc4400_7 : List Nat := trace_cccc4400cccc4400_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc4400cccc4400_7 : LowU true 0xcccc4400cccc4400 target 7 :=
  prove_lowU_T true true 0xcccc4400cccc4400 target 0x8ccc040088c04000 [10, 18, 19, 26, 30, 46, 62] [0x400, 0x40000, 0x80000, 0x4000000, 0x40000000, 0x400000000000, 0x4000000000000000] [0x440000004400, 0xc0c04400c0c04400, 0xcc884400cc884400, 0x4400cccc4400, 0x4444440044444400, 0xcccc0000cccc0000, 0x8888440088884400, 0xcccc4400, 0xc0c04000c0c04000] [3, 6, 6, 6, 5, 5, 5, 4, 3] 6 trace_cccc4400cccc4400_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c04400c0c04400_6⟩, ⟨⟨by decide, by decide, by decide, f_cc884400cc884400_6⟩, ⟨⟨by decide, by decide, by decide, f_4400cccc4400_6⟩, ⟨⟨by decide, by decide, by decide, f_4444440044444400_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc0000cccc0000_5⟩, ⟨⟨by decide, by decide, by decide, f_8888440088884400_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc4400_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c04000c0c04000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ee0000004400_5 : LowU true 0xee0000004400 target 5 :=
  prove_lowU true true 0xee0000004400 target 0xac0000004000 [10, 41, 46] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ee0000000000_3 : LowU true 0xee0000000000 target 3 :=
  prove_lowU true true 0xee0000000000 target 0xac0000000000 [41, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa000000cc00_4 : LowU true 0xaa000000cc00 target 4 :=
  prove_lowU true false 0xaa000000cc00 target 0x20000008c00 [14, 43, 45, 47] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa0000008800_2 : LowU true 0xaa0000008800 target 2 :=
  prove_lowU true false 0xaa0000008800 target 0x20000008800 [43, 45, 47] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
