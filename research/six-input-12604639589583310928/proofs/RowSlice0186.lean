import RowSlice0185

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows5555ff004444cc00h8

def floors : List (Nat × Nat) := [(0xee000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ee000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x5555ff004444cc00 target 8 :=
  certifiedFloor 0x5555ff004444cc00 target 0x5111530044048c00 7 false (RootEleven.points 0x444ac0000404000)
    [[0x4444cc00, 0xaa0000008800, 0xff000000cc00, 0x55000000440000, 0x5050f0004040c00, 0x1111330000000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows5555ff004444cc00h8

lemma f_5555ff004444cc00_8 : LowU true 0x5555ff004444cc00 target 8 := Rows5555ff004444cc00h8.result

namespace Rowsaaaaff008888cc00h8

def floors : List (Nat × Nat) := [(0xee000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ee000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaaaaff008888cc00 target 8 :=
  certifiedFloor 0xaaaaff008888cc00 target 0xaaa8ac0088804000 7 true (RootEleven.points 0x2530000088c00)
    [[0x8888cc00, 0x550000004400, 0xff000000cc00, 0xaa000000880000, 0xa0a0f0008080c00, 0x2222330000000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsaaaaff008888cc00h8

lemma f_aaaaff008888cc00_8 : LowU true 0xaaaaff008888cc00 target 8 := Rowsaaaaff008888cc00h8.result

namespace Rowsf0fff000c0ccc0h8

def floors : List (Nat × Nat) := [(0xee000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ee000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf0fff000c0ccc0 target 8 :=
  certifiedFloor 0xf0fff000c0ccc0 target 0xe0ace000c04040 7 true (RootEleven.points 0x10531000008c80)
    [[0xc0ccc0, 0xf0000000c00, 0xff000000cc00, 0xfff00000ccc0, 0x30333000000000, 0x50555000404440]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsf0fff000c0ccc0h8

lemma f_f0fff000c0ccc0_8 : LowU true 0xf0fff000c0ccc0 target 8 := Rowsf0fff000c0ccc0h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2200ee000000cc00_7 : LowU true 0x2200ee000000cc00 target 7 :=
  prove_lowU true true 0x2200ee000000cc00 target 0x2200ac0000004000 [10, 11, 15, 41, 46] [0xee000000cc00] [6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ee000000cc00_6⟩, True.intro⟩ (by decide +kernel)

namespace Rows3333ff330000cc00h8

def floors : List (Nat × Nat) := [(0x2200ee000000cc00,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_2200ee000000cc00_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x3333ff330000cc00 target 8 :=
  certifiedFloor 0x3333ff330000cc00 target 0x1113531300008c00 7 false (RootEleven.points 0x2220ac2000004000)
    [[0xcc00, 0xcc000000cc00, 0xff330000cc00, 0x33003300000000, 0x3030f0300000c00, 0x1111551100004400]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows3333ff330000cc00h8

lemma f_3333ff330000cc00_8 : LowU true 0x3333ff330000cc00 target 8 := Rows3333ff330000cc00h8.result

namespace Rows5555ffff4400cc00h8

def floors : List (Nat × Nat) := [(0xff000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ff000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x5555ffff4400cc00 target 8 :=
  certifiedFloor 0x5555ffff4400cc00 target 0x5111531344008c00 7 false (RootEleven.points 0x444acec00004000)
    [[0x4400cc00, 0xaaaa00008800, 0xffff0000cc00, 0x5500ff00000000, 0x5050f0f04000c00, 0x1111333300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows5555ffff4400cc00h8

lemma f_5555ffff4400cc00_8 : LowU true 0x5555ffff4400cc00 target 8 := Rows5555ffff4400cc00h8.result

namespace Rowsaa00ff558800cc44h8

def floors : List (Nat × Nat) := [(0xff000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ff000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaa00ff558800cc44 target 8 :=
  certifiedFloor 0xaa00ff558800cc44 target 0xaa00ac4488004040 7 true (RootEleven.points 0x531100008c04)
    [[0x8800cc44, 0x5500000044, 0x555500004444, 0xff550000cc44, 0xa000f0508000c04, 0x2200331100000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsaa00ff558800cc44h8

lemma f_aa00ff558800cc44_8 : LowU true 0xaa00ff558800cc44 target 8 := Rowsaa00ff558800cc44h8.result

namespace Rows5550fff04440ccc0h8

def floors : List (Nat × Nat) := [(0xff000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ff000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x5550fff04440ccc0 target 8 :=
  certifiedFloor 0x5550fff04440ccc0 target 0x5110531044008c80 7 false (RootEleven.points 0x440ace000404040)
    [[0x4440ccc0, 0xaaa000008880, 0xfff00000ccc0, 0x5000f0004000c0, 0x5000f0004000c00, 0x1110333000000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows5550fff04440ccc0h8

lemma f_5550fff04440ccc0_8 : LowU true 0x5550fff04440ccc0 target 8 := Rows5550fff04440ccc0h8.result

namespace Rows5500ff004444cccch8

def floors : List (Nat × Nat) := [(0xff000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ff000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x5500ff004444cccc target 8 :=
  certifiedFloor 0x5500ff004444cccc target 0x5100530044048c8c 7 false (RootEleven.points 0x400ac0000404040)
    [[0x4400cc, 0x4444cccc, 0xaa0000008888, 0xff000000cccc, 0x5000f0004040c0c, 0x1100330000000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows5500ff004444cccch8

lemma f_5500ff004444cccc_8 : LowU true 0x5500ff004444cccc target 8 := Rows5500ff004444cccch8.result

end SixInput128114
