import RowSlice0202

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000cc_4 : LowU true 0xff000000cc target 4 :=
  prove_lowU true false 0xff000000cc target 0x130000008c [6, 34, 35, 37, 38, 39] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55aa00004488_5 : LowU true 0x55aa00004488 target 5 :=
  prove_lowU true false 0x55aa00004488 target 0x510200000488 [14, 35, 37, 39, 42] [0x550000004400] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_550000004400_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa000044cc_4 : LowU true 0xaa000044cc target 4 :=
  prove_lowU true false 0xaa000044cc target 0x20000048c [6, 14, 35, 37, 39] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_1133000044cc_4_0 : List Nat := [0x8808a0800822800, 0x8228008208008a2, 0x800022880020800, 0x22880820800820, 0x800822800020800, 0x800840800880800, 0x880800800800800, 0x800880800840800, 0x800840800800800]
def trace_1133000044cc_4 : List Nat := trace_1133000044cc_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_1133000044cc_4 : LowU true 0x1133000044cc target 4 :=
  prove_lowU_T true false 0x1133000044cc target 0x11130000048c [6, 14, 37] [0x40, 0x4000, 0x2000000000] [] [] 3 trace_1133000044cc_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)

def trace_55ff000044cc_7_0 : List Nat := [0xc98800c3820003, 0x1881440220040c3, 0x8a0e4001260005, 0x71410cc042087, 0x1810442811452a2, 0x104109800104045, 0x8b040800146205, 0x3438800cd0c2087, 0x1220043440821c2, 0x4134588014614d, 0x438c004208708b, 0x8800420870810c1, 0x1146041101044]
def trace_55ff000044cc_7 : List Nat := trace_55ff000044cc_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55ff000044cc_7 : LowU true 0x55ff000044cc target 7 :=
  prove_lowU_T true false 0x55ff000044cc target 0x51130000048c [6, 14, 34, 35, 37, 38, 39, 42] [0x40, 0x4000, 0x400000000, 0x800000000, 0x2000000000, 0x4000000000, 0x8000000000, 0x40000000000] [0x44cc000044cc, 0x55f0000044c0, 0x555500004444, 0x550000004400, 0x50f0000040c0, 0x51f3000040c0, 0x50fa000040c8, 0x50f0000044cc, 0x55ff00000000, 0xff000000cc, 0x55aa00004488, 0xaa000044cc, 0x1133000044cc] [5, 6, 5, 4, 5, 6, 6, 6, 4, 4, 5, 4, 4] 6 trace_55ff000044cc_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44cc000044cc_5⟩, ⟨⟨by decide, by decide, by decide, f_55f0000044c0_6⟩, ⟨⟨by decide, by decide, by decide, f_555500004444_5⟩, ⟨⟨by decide, by decide, by decide, f_550000004400_4⟩, ⟨⟨by decide, by decide, by decide, f_50f0000040c0_5⟩, ⟨⟨by decide, by decide, by decide, f_51f3000040c0_6⟩, ⟨⟨by decide, by decide, by decide, f_50fa000040c8_6⟩, ⟨⟨by decide, by decide, by decide, f_50f0000044cc_6⟩, ⟨⟨by decide, by decide, by decide, f_55ff00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_ff000000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_55aa00004488_5⟩, ⟨⟨by decide, by decide, by decide, f_aa000044cc_4⟩, ⟨⟨by decide, by decide, by decide, f_1133000044cc_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

namespace Rowsaa55ff008844cch8

def floors : List (Nat × Nat) := [(0x55ff000044cc,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_55ff000044cc_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaa55ff008844cc target 8 :=
  certifiedFloor 0xaa55ff008844cc target 0x251130008048c 7 false (RootEleven.points 0xa804ec00804040)
    [[0x8844cc, 0x550000004400, 0x555500004444, 0x55ff000044cc, 0xa050f0008040c, 0x22113300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsaa55ff008844cch8

lemma f_aa55ff008844cc_8 : LowU true 0xaa55ff008844cc target 8 := Rowsaa55ff008844cch8.result

namespace Rows550055ff440044cch8

def floors : List (Nat × Nat) := [(0x55ff000044cc,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_55ff000044cc_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x550055ff440044cc target 8 :=
  certifiedFloor 0x550055ff440044cc target 0x510051134400048c 7 false (RootEleven.points 0x40004ec00004040)
    [[0x440044cc, 0xaa00000088, 0xff000000cc, 0x55ff000044cc, 0x500050f0400040c, 0x1100113300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows550055ff440044cch8

lemma f_550055ff440044cc_8 : LowU true 0x550055ff440044cc target 8 := Rows550055ff440044cch8.result

namespace Rows55ff44cc44cch8

def floors : List (Nat × Nat) := [(0x55ff000044cc,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_55ff000044cc_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x55ff44cc44cc target 8 :=
  certifiedFloor 0x55ff44cc44cc target 0x5113440c048c 7 false (RootEleven.points 0x4ec00c04040)
    [[0x44cc0000, 0x44cc44cc, 0xaa00880088, 0xff00cc00cc, 0x50f040c040c, 0x113300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows55ff44cc44cch8

lemma f_55ff44cc44cc_8 : LowU true 0x55ff44cc44cc target 8 := Rows55ff44cc44cch8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55558888cccc_8 : LowU true 0x55558888cccc target 8 :=
  prove_lowU true false 0x55558888cccc target 0x511100088c8c [6, 14, 23, 27, 31, 34, 38, 42] [0x44448888cccc] [7] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44448888cccc_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
