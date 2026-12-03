import RowSlice0032

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff00f0cccc00c0h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xcccc00c0,5), (0xaa00f0008800c0,6), (0xf00f0000c00c0,5), (0x5f5f00004c4c0000,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_cccc00c0_5,⟨f_aa00f0008800c0_6,⟨f_f00f0000c00c0_5,⟨f_5f5f00004c4c0000_6,True.intro⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff00f0cccc00c0 target 8 :=
  certifiedFloor 0xffff00f0cccc00c0 target 0xaeec00e088c00040 7 true (RootEleven.points 0x51130010440c0080)
    [[0xcccc00c0, 0xf0000000c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333003000000000, 0x5555005044440040]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff00f0cccc00c0h8

lemma f_ffff00f0cccc00c0_8 : LowU true 0xffff00f0cccc00c0 target 8 := Rowsffff00f0cccc00c0h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c0000000c0_3 : LowU true 0xc0c0000000c0 target 3 :=
  prove_lowU true true 0xc0c0000000c0 target 0x80c000000040 [7, 46] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888c0c0008800c0_5 : LowU true 0x8888c0c0008800c0 target 5 :=
  prove_lowU true true 0x8888c0c0008800c0 target 0x888880c000800040 [7, 19, 46] [0xc0c0000000c0] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0000000c0_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0c000cc00c0_5 : LowU true 0xc0c000cc00c0 target 5 :=
  prove_lowU true true 0xc0c000cc00c0 target 0x80c000c00040 [7, 18, 19, 46] [0xc0c0000000c0] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c0000000c0_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccc000000cc0000_4 : LowU true 0xcccc000000cc0000 target 4 :=
  prove_lowU true true 0xcccc000000cc0000 target 0x8ccc000000c00000 [18, 19, 62] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
