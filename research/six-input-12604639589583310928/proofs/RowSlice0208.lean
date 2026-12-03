import RowSlice0207

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccc0000h8

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffffcccc0000 target 8 :=
  certifiedFloor 0xffffffffcccc0000 target 0xaeecacec88c00000 7 true (RootEleven.points 0x51135313440c0000)
    [[0xcccc0000, 0xffff00000000, 0xff00ff00cc0000, 0xf0f0f0f0c0c0000, 0x3333333300000000, 0x5555555544440000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffffffcccc0000h8

lemma f_ffffffffcccc0000_8 : LowU true 0xffffffffcccc0000 target 8 := Rowsffffffffcccc0000h8.result

namespace Rowsffff3333cccc0000h8

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff3333cccc0000 target 8 :=
  certifiedFloor 0xffff3333cccc0000 target 0x51131313440c0000 7 false (RootEleven.points 0xaeec202088c00000)
    [[0xcccc0000, 0x333300000000, 0xff003300cc0000, 0xf0f03030c0c0000, 0x3333333300000000, 0x5555111144440000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff3333cccc0000h8

lemma f_ffff3333cccc0000_8 : LowU true 0xffff3333cccc0000 target 8 := Rowsffff3333cccc0000h8.result

namespace Rowsffff00cccccc00cch8

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff00cccccc00cc target 8 :=
  certifiedFloor 0xffff00cccccc00cc target 0xaeec00cc88c00040 7 true (RootEleven.points 0x51130000440c008c)
    [[0xcccc00cc, 0xcc000000cc, 0xff00cc00cc00cc, 0xf0f000c0c0c000c, 0x3333000000000000, 0x5555004444440044]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff00cccccc00cch8

lemma f_ffff00cccccc00cc_8 : LowU true 0xffff00cccccc00cc target 8 := Rowsffff00cccccc00cch8.result

namespace Rowsffff0000cccc0c0ch8

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff0000cccc0c0c target 8 :=
  certifiedFloor 0xffff0000cccc0c0c target 0x51130000440c0c0c 7 false (RootEleven.points 0xaeec000088c00000)
    [[0xc0c, 0xcccc0c0c, 0xff000000cc000c, 0xf0f00000c0c0c0c, 0x3333000000000000, 0x5555000044440404]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff0000cccc0c0ch8

lemma f_ffff0000cccc0c0c_8 : LowU true 0xffff0000cccc0c0c target 8 := Rowsffff0000cccc0c0ch8.result

namespace Rowsffff5050cccc4040h8

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff5050cccc4040 target 8 :=
  certifiedFloor 0xffff5050cccc4040 target 0xaeec004088c04040 7 true (RootEleven.points 0x51135010440c0000)
    [[0xcccc4040, 0x505000004040, 0xff005000cc0040, 0xf0f00000c0c0000, 0x3333101000000000, 0x5555505044444040]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff5050cccc4040h8

lemma f_ffff5050cccc4040_8 : LowU true 0xffff5050cccc4040 target 8 := Rowsffff5050cccc4040h8.result

namespace Rowsffff0000cccc00cch8

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff0000cccc00cc target 8 :=
  certifiedFloor 0xffff0000cccc00cc target 0xaeec000088c00040 7 true (RootEleven.points 0x51130000440c008c)
    [[0xcc, 0xcccc00cc, 0xff000000cc00cc, 0xf0f00000c0c000c, 0x3333000000000000, 0x5555000044440044]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff0000cccc00cch8

lemma f_ffff0000cccc00cc_8 : LowU true 0xffff0000cccc00cc target 8 := Rowsffff0000cccc00cch8.result

namespace Rowsffff2222cccc0000h8

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff2222cccc0000 target 8 :=
  certifiedFloor 0xffff2222cccc0000 target 0xaeec202088c00000 7 true (RootEleven.points 0x51130202440c0000)
    [[0xcccc0000, 0x222200000000, 0xff002200cc0000, 0xf0f02020c0c0000, 0x3333222200000000, 0x5555000044440000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff2222cccc0000h8

lemma f_ffff2222cccc0000_8 : LowU true 0xffff2222cccc0000 target 8 := Rowsffff2222cccc0000h8.result

namespace Rowsffff0000cccc8888h8

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff0000cccc8888 target 8 :=
  certifiedFloor 0xffff0000cccc8888 target 0x51130000440c8888 7 false (RootEleven.points 0xaeec000088c00000)
    [[0x8888, 0xcccc8888, 0xff000000cc0088, 0xf0f00000c0c0808, 0x3333000000000000, 0x5555000044440000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff0000cccc8888h8

lemma f_ffff0000cccc8888_8 : LowU true 0xffff0000cccc8888 target 8 := Rowsffff0000cccc8888h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_33000000cc00_4 : LowU true 0x33000000cc00 target 4 :=
  prove_lowU true false 0x33000000cc00 target 0x130000008c00 [14, 45] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
