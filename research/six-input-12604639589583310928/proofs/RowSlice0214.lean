import RowSlice0213

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsccccaaaacccc8888h8

def floors : List (Nat × Nat) := [(0xcccc8888cccc8888,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccc8888cccc8888_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xccccaaaacccc8888 target 8 :=
  certifiedFloor 0xccccaaaacccc8888 target 0x8ccca8a888c00000 7 true (RootEleven.points 0x40000202440c8888)
    [[0xcccc8888, 0x222200000000, 0xaaaa00008888, 0xcc00aa00cc0088, 0xc0c0a0a0c0c0808, 0x4444000044440000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsccccaaaacccc8888h8

lemma f_ccccaaaacccc8888_8 : LowU true 0xccccaaaacccc8888 target 8 := Rowsccccaaaacccc8888h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8000840c840c8_5 : LowU true 0x8000840c840c8 target 5 :=
  prove_lowU true true 0x8000840c840c8 target 0x8000800c04040 [3, 7, 19, 30] [0x40c040c0] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_40c040c0_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40c840c840c840c8_5 : LowU true 0x40c840c840c840c8 target 5 :=
  prove_lowU true true 0x40c840c840c840c8 target 0xc800c800c04040 [3, 7, 19, 30, 46, 62] [0x8000840c840c8] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_8000840c840c8_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40cc40cc_4 : LowU true 0x40cc40cc target 4 :=
  prove_lowU true false 0x40cc40cc target 0x400c008c [6, 14, 22, 23] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40cc000040cc_4 : LowU true 0x40cc000040cc target 4 :=
  prove_lowU true true 0x40cc000040cc target 0xcc00004040 [2, 3, 7, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4000404440004044_4 : LowU true 0x4000404440004044 target 4 :=
  prove_lowU true false 0x4000404440004044 target 0x4000400040000004 [6, 14, 34, 38] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_400040cc400040cc_5 : LowU true 0x400040cc400040cc target 5 :=
  prove_lowU true false 0x400040cc400040cc target 0x400040004000008c [6, 14, 34, 35, 38, 39] [0x4000404440004044] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4000404440004044_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4000400040c040c0_4 : LowU true 0x4000400040c040c0 target 4 :=
  prove_lowU true false 0x4000400040c040c0 target 0x4000400040000080 [6, 14, 22, 23] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4000400040cc40cc_5 : LowU true 0x4000400040cc40cc target 5 :=
  prove_lowU true false 0x4000400040cc40cc target 0x40004000400c008c [6, 14, 22, 23] [0x4000400040c040c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4000400040c040c0_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40c040c040c040c0_4 : LowU true 0x40c040c040c040c0 target 4 :=
  prove_lowU true true 0x40c040c040c040c0 target 0xc000c000c04040 [7, 30, 46, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_400c400c400c400c_4_0 : List Nat := [0x8008208008c0840, 0x8218008e0800800, 0x800861840860800, 0x20800823800820, 0x840820800023840, 0x880800800800800, 0x840800800800840, 0x800000000800800, 0x800800840800800]
def trace_400c400c400c400c_4 : List Nat := trace_400c400c400c400c_4_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_400c400c400c400c_4 : LowU true 0x400c400c400c400c target 4 :=
  prove_lowU_T true false 0x400c400c400c400c target 0x40004000400c000c [14, 34, 35, 50, 51] [0x4000, 0x400000000, 0x800000000, 0x4000000000000, 0x8000000000000] [] [] 3 trace_400c400c400c400c_4
    (by decide +kernel) (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40cc40cc40cc40cc_6 : LowU true 0x40cc40cc40cc40cc target 6 :=
  prove_lowU true true 0x40cc40cc40cc40cc target 0xcc00cc00c04040 [2, 3, 7, 18, 19, 30, 46, 62] [0x40c840c840c840c8, 0x40cc40cc, 0x40cc000040cc, 0x400040cc400040cc, 0x4000400040cc40cc, 0x40c040c040c040c0, 0x4044404440444044, 0x4088408840884088, 0x88008800880088, 0x400c400c400c400c] [5, 4, 4, 5, 5, 4, 4, 5, 2, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_40c840c840c840c8_5⟩, ⟨⟨by decide, by decide, by decide, f_40cc40cc_4⟩, ⟨⟨by decide, by decide, by decide, f_40cc000040cc_4⟩, ⟨⟨by decide, by decide, by decide, f_400040cc400040cc_5⟩, ⟨⟨by decide, by decide, by decide, f_4000400040cc40cc_5⟩, ⟨⟨by decide, by decide, by decide, f_40c040c040c040c0_4⟩, ⟨⟨by decide, by decide, by decide, f_4044404440444044_4⟩, ⟨⟨by decide, by decide, by decide, f_4088408840884088_5⟩, ⟨⟨by decide, by decide, by decide, f_88008800880088_2⟩, ⟨⟨by decide, by decide, by decide, f_400c400c400c400c_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_1030103040c040c0_5 : LowU true 0x1030103040c040c0 target 5 :=
  prove_lowU true false 0x1030103040c040c0 target 0x1010101040000080 [6, 14, 22, 23, 37, 53] [0x30003000c000c0] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_30003000c000c0_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
