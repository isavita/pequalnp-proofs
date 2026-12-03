import RowSlice0034

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f000cc00c0h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xaa00f0008800c0,6), (0xccccc0c000cc00c0,6), (0xf0ff0f000000000,5), (0x5555000000440000,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_aa00f0008800c0_6,⟨f_ccccc0c000cc00c0_6,⟨f_f0ff0f000000000_5,⟨f_5555000000440000_4,True.intro⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfffff0f000cc00c0 target 8 :=
  certifiedFloor 0xfffff0f000cc00c0 target 0xaeeca0e000c00040 7 true (RootEleven.points 0x51135010000c0080)
    [[0xcc00c0, 0xf0f0000000c0, 0xff00f000cc00c0, 0xf0f0000000c0000, 0x3333303000000000, 0x5555505000440040]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsfffff0f000cc00c0h8

lemma f_fffff0f000cc00c0_8 : LowU true 0xfffff0f000cc00c0 target 8 := Rowsfffff0f000cc00c0h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40c0000040c0_3 : LowU true 0x40c0000040c0 target 3 :=
  prove_lowU true true 0x40c0000040c0 target 0xc000004040 [7, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50f000000000_2 : LowU true 0x50f000000000 target 2 :=
  prove_lowU true false 0x50f000000000 target 0x501000000000 [37, 38, 39] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_505000004040_2 : LowU true 0x505000004040 target 2 :=
  prove_lowU true false 0x505000004040 target 0x501000000000 [6, 14, 38] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
