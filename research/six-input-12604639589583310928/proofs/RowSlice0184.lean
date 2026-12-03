import RowSlice0183

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows5500ffff4400cccch8

def floors : List (Nat × Nat) := [(0xf5f50000c4c4,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f5f50000c4c4_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x5500ffff4400cccc target 8 :=
  certifiedFloor 0x5500ffff4400cccc target 0x5100531344008c8c 7 false (RootEleven.points 0x400acec00004040)
    [[0x4400cccc, 0xff000000cc, 0xaaaa00008888, 0xffff0000cccc, 0x5000f0f04000c0c, 0x1100333300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows5500ffff4400cccch8

lemma f_5500ffff4400cccc_8 : LowU true 0x5500ffff4400cccc target 8 := Rows5500ffff4400cccch8.result

namespace Rowsaa00ffff8800cccch8

def floors : List (Nat × Nat) := [(0xf5f50000c4c4,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f5f50000c4c4_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaa00ffff8800cccc target 8 :=
  certifiedFloor 0xaa00ffff8800cccc target 0xaa00acec88004040 7 true (RootEleven.points 0x531300008c8c)
    [[0x8800cccc, 0xff000000cc, 0x555500004444, 0xffff0000cccc, 0xa000f0f08000c0c, 0x2200333300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsaa00ffff8800cccch8

lemma f_aa00ffff8800cccc_8 : LowU true 0xaa00ffff8800cccc target 8 := Rowsaa00ffff8800cccch8.result

namespace Rowsaaaaffff0000cccch8

def floors : List (Nat × Nat) := [(0xf5f50000c4c4,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f5f50000c4c4_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaaaaffff0000cccc target 8 :=
  certifiedFloor 0xaaaaffff0000cccc target 0xaaa8acec00004040 7 true (RootEleven.points 0x2531300008c8c)
    [[0xcccc, 0x555500004444, 0xffff0000cccc, 0xaa00ff000000cc, 0xa0a0f0f00000c0c, 0x2222333300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsaaaaffff0000cccch8

lemma f_aaaaffff0000cccc_8 : LowU true 0xaaaaffff0000cccc target 8 := Rowsaaaaffff0000cccch8.result

namespace Rows3300ffff0000cccch8

def floors : List (Nat × Nat) := [(0xf5f50000c4c4,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f5f50000c4c4_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x3300ffff0000cccc target 8 :=
  certifiedFloor 0x3300ffff0000cccc target 0x1100531300008c8c 7 false (RootEleven.points 0x2200acec00004040)
    [[0xcccc, 0xff000000cc, 0xcccc0000cccc, 0xffff0000cccc, 0x3000f0f00000c0c, 0x1100555500004444]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows3300ffff0000cccch8

lemma f_3300ffff0000cccc_8 : LowU true 0x3300ffff0000cccc target 8 := Rows3300ffff0000cccch8.result

namespace Rowsffff00cccccch8

def floors : List (Nat × Nat) := [(0xf5f50000c4c4,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f5f50000c4c4_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff00cccccc target 8 :=
  certifiedFloor 0xffff00cccccc target 0x5313000c8c8c 7 false (RootEleven.points 0xacec00c04040)
    [[0xcc0000, 0xcccccc, 0xff00cc00cc, 0xf0f000c0c0c, 0x333300000000, 0x555500444444]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff00cccccch8

lemma f_ffff00cccccc_8 : LowU true 0xffff00cccccc target 8 := Rowsffff00cccccch8.result

namespace Rowsaaffff0088cccch8

def floors : List (Nat × Nat) := [(0xf5f50000c4c4,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f5f50000c4c4_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaaffff0088cccc target 8 :=
  certifiedFloor 0xaaffff0088cccc target 0x2531300088c8c 7 false (RootEleven.points 0xa8acec00804040)
    [[0x88cccc, 0x555500004444, 0xff000000cc00, 0xffff0000cccc, 0xa0f0f00080c0c, 0x22333300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsaaffff0088cccch8

lemma f_aaffff0088cccc_8 : LowU true 0xaaffff0088cccc target 8 := Rowsaaffff0088cccch8.result

namespace Rowsffff8888cccch8

def floors : List (Nat × Nat) := [(0xf5f50000c4c4,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f5f50000c4c4_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff8888cccc target 8 :=
  certifiedFloor 0xffff8888cccc target 0x531300088c8c 7 false (RootEleven.points 0xacec88804040)
    [[0x88880000, 0x8888cccc, 0xff008800cc, 0xf0f08080c0c, 0x333300000000, 0x555500004444]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff8888cccch8

lemma f_ffff8888cccc_8 : LowU true 0xffff8888cccc target 8 := Rowsffff8888cccch8.result

namespace Rowsa0affff0808cccch8

def floors : List (Nat × Nat) := [(0xf5f50000c4c4,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f5f50000c4c4_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xa0affff0808cccc target 8 :=
  certifiedFloor 0xa0affff0808cccc target 0x2531300088c8c 7 false (RootEleven.points 0xa08acec08004040)
    [[0x808cccc, 0x555500004444, 0xf0f00000c0c0, 0xffff0000cccc, 0xa00ff000800cc, 0x202333300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsa0affff0808cccch8

lemma f_a0affff0808cccc_8 : LowU true 0xa0affff0808cccc target 8 := Rowsa0affff0808cccch8.result

namespace Rowsffff0c0ccccch8

def floors : List (Nat × Nat) := [(0xf5f50000c4c4,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f5f50000c4c4_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff0c0ccccc target 8 :=
  certifiedFloor 0xffff0c0ccccc target 0x5313040c8c8c 7 false (RootEleven.points 0xacec08004040)
    [[0xc0c0000, 0xc0ccccc, 0xff000c00cc, 0xf0f0c0c0c0c, 0x333300000000, 0x555504044444]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff0c0ccccch8

lemma f_ffff0c0ccccc_8 : LowU true 0xffff0c0ccccc target 8 := Rowsffff0c0ccccch8.result

end SixInput128114
