import RowSlice0177

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsf5f0f5f0c4c0c4c0h8

def floors : List (Nat × Nat) := [(0xc400c400c400c400,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c400c400c400c400_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf5f0f5f0c4c0c4c0 target 8 :=
  certifiedFloor 0xf5f0f5f0c4c0c4c0 target 0xa4e0a4e080c04040 7 true (RootEleven.points 0x5110511044008480)
    [[0xc4c0c4c0, 0xf5f00000c4c0, 0xf000f000c000c0, 0x500050004000400, 0x3130313000000000, 0x5550555044404440]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsf5f0f5f0c4c0c4c0h8

lemma f_f5f0f5f0c4c0c4c0_8 : LowU true 0xf5f0f5f0c4c0c4c0 target 8 := Rowsf5f0f5f0c4c0c4c0h8.result

namespace Rowsf500f5f5c400c4c4h8

def floors : List (Nat × Nat) := [(0xc400c400c400c400,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c400c400c400c400_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf500f5f5c400c4c4 target 8 :=
  certifiedFloor 0xf500f5f5c400c4c4 target 0x5100511144008484 7 false (RootEleven.points 0xa400a4e480004040)
    [[0xc400c4c4, 0xf5000000c4, 0xf5f50000c4c4, 0x500050504000404, 0x3100313100000000, 0x5500555544004444]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsf500f5f5c400c4c4h8

lemma f_f500f5f5c400c4c4_8 : LowU true 0xf500f5f5c400c4c4 target 8 := Rowsf500f5f5c400c4c4h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44004400cc88cc88_7 : LowU true 0x44004400cc88cc88 target 7 :=
  prove_lowU true false 0x44004400cc88cc88 target 0x4000400044088c88 [14, 23, 27, 31, 42, 58] [0x44004400cc00cc00] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44004400cc00cc00_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55005500cc88cc88_8 : LowU true 0x55005500cc88cc88 target 8 :=
  prove_lowU true false 0x55005500cc88cc88 target 0x5100510044088c88 [14, 23, 27, 31, 42, 58] [0x44004400cc88cc88] [7] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44004400cc88cc88_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
