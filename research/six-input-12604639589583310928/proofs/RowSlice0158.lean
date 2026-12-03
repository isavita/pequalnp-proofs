import RowSlice0157

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows2222eeee0000cccch8

def floors : List (Nat × Nat) := [(0xee000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ee000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x2222eeee0000cccc target 8 :=
  certifiedFloor 0x2222eeee0000cccc target 0x2220acec00004040 7 true (RootEleven.points 0x2420200008c8c)
    [[0xcccc, 0x444400004444, 0xcccc0000cccc, 0xeeee0000cccc, 0x2200ee000000cc, 0x2020e0e00000c0c]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows2222eeee0000cccch8

lemma f_2222eeee0000cccc_8 : LowU true 0x2222eeee0000cccc target 8 := Rows2222eeee0000cccch8.result

namespace Rowsffffff000000cc00h8

def floors : List (Nat × Nat) := [(0xee000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ee000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffff000000cc00 target 8 :=
  certifiedFloor 0xffffff000000cc00 target 0xaeecac0000004000 7 true (RootEleven.points 0x5113530000008c00)
    [[0xcc00, 0xff000000cc00, 0xff000000000000, 0xf0f0f0000000c00, 0x3333330000000000, 0x5555550000004400]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffff000000cc00h8

lemma f_ffffff000000cc00_8 : LowU true 0xffffff000000cc00 target 8 := Rowsffffff000000cc00h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_300cf000000cc00_6 : LowU true 0x300cf000000cc00 target 6 :=
  prove_lowU true false 0x300cf000000cc00 target 0x100430000008c00 [14, 42, 43, 47, 57] [0xc0000000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_454500004444_5 : LowU true 0x454500004444 target 5 :=
  prove_lowU true false 0x454500004444 target 0x410100000404 [6, 14, 34, 38, 42] [0x444400004444] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_303cf0000000000_5 : LowU true 0x303cf0000000000 target 5 :=
  prove_lowU true false 0x303cf0000000000 target 0x103430000000000 [42, 43, 47, 57] [0x300cf0000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_300cf0000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4747470000000000_5 : LowU true 0x4747470000000000 target 5 :=
  prove_lowU true false 0x4747470000000000 target 0x4103430000000000 [42, 50, 54, 57, 58] [0x4747000000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4747000000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cfcf000000000000_4 : LowU true 0xcfcf000000000000 target 4 :=
  prove_lowU true true 0xcfcf000000000000 target 0x8ecc000000000000 [48, 49, 56, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cf00cf0000000000_4 : LowU true 0xcf00cf0000000000 target 4 :=
  prove_lowU true true 0xcf00cf0000000000 target 0x8e008c0000000000 [40, 41, 46, 56, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8a8acf0000000000_4 : LowU true 0x8a8acf0000000000 target 4 :=
  prove_lowU true true 0x8a8acf0000000000 target 0x8a888c0000000000 [40, 41, 46, 49] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0f0000000000_3 : LowU true 0xf0f0f0000000000 target 3 :=
  prove_lowU true true 0xf0f0f0000000000 target 0xe0c0c0000000000 [40, 41, 48, 49, 56] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cf0000000000_2 : LowU true 0xcf0000000000 target 2 :=
  prove_lowU true false 0xcf0000000000 target 0x430000000000 [42, 43, 47] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c3c3c30000000000_4 : LowU true 0xc3c3c30000000000 target 4 :=
  prove_lowU true false 0xc3c3c30000000000 target 0x4103430000000000 [47, 54, 55, 57, 63] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4545cf0000000000_3 : LowU true 0x4545cf0000000000 target 3 :=
  prove_lowU true false 0x4545cf0000000000 target 0x4101430000000000 [42, 43, 47, 50, 54, 58] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

def trace_cfcfcf0000000000_6_0 : List Nat := [0x43041043103880, 0x410400e2003041, 0x10a122001041880, 0x8208824510a105, 0x2082201041900, 0x2471c7144000100, 0x1430c10411830c3, 0x41066123001041, 0x126126004984980, 0x2020822099048c0, 0x2082]
def trace_cfcfcf0000000000_6 : List Nat := trace_cfcfcf0000000000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cfcfcf0000000000_6 : LowU true 0xcfcfcf0000000000 target 6 :=
  prove_lowU_T true true 0xcfcfcf0000000000 target 0x8ecc8c0000000000 [40, 41, 46, 48, 49, 56, 62] [0x10000000000, 0x20000000000, 0x400000000000, 0x1000000000000, 0x2000000000000, 0x100000000000000, 0x4000000000000000] [0x303cf0000000000, 0x4747470000000000, 0xcfcf000000000000, 0xcf00cf0000000000, 0x8a8acf0000000000, 0xf0f0f0000000000, 0xcf0000000000, 0xcacaca0000000000, 0xc3c3c30000000000, 0x4545cf0000000000] [5, 5, 4, 4, 4, 3, 2, 4, 4, 3] 5 trace_cfcfcf0000000000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_303cf0000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_4747470000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_cfcf000000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_cf00cf0000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_8a8acf0000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_f0f0f0000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_cf0000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_cacaca0000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_c3c3c30000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_4545cf0000000000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00cc000000cc00_5 : LowU true 0xf00cc000000cc00 target 5 :=
  prove_lowU true true 0xf00cc000000cc00 target 0xe008c0000004000 [10, 11, 15, 46, 56] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00cc000000c000_5 : LowU true 0xf00cc000000c000 target 5 :=
  prove_lowU true true 0xf00cc000000c000 target 0xe008c0000004000 [15, 46, 56] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0fcccc0000c0c0_6 : LowU true 0xf0fcccc0000c0c0 target 6 :=
  prove_lowU true true 0xf0fcccc0000c0c0 target 0xe0c8ccc00004040 [7, 15, 46, 48, 49, 56] [0xf00cc000000c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f00cc000000c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_505444400004444_5 : LowU true 0x505444400004444 target 5 :=
  prove_lowU true true 0x505444400004444 target 0x404044400004040 [2, 10, 46, 48, 56] [0x444400004444] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0fcccc00000000_4 : LowU true 0xf0fcccc00000000 target 4 :=
  prove_lowU true true 0xf0fcccc00000000 target 0xe0c8ccc00000000 [46, 48, 49, 56] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f00cc000000cc_3 : LowU true 0xf00cc000000cc target 3 :=
  prove_lowU true true 0xf00cc000000cc target 0xc00cc00000040 [2, 3, 7, 48, 49] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
