import RowSlice0015

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff0000cccc0000h7

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0x44440000cccc0000,5), (0x4c4c00004c4c0000,5), (0xfa0000c8c80000,6), (0x77000000440000,4), (0x55000000cccc0000,6), (0x7722000044000000,5), (0x4477000044440000,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_44440000cccc0000_5,⟨f_4c4c00004c4c0000_5,⟨f_fa0000c8c80000_6,⟨f_77000000440000_4,⟨f_55000000cccc0000_6,⟨f_7722000044000000_5,⟨f_4477000044440000_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffff0000cccc0000 target 0xaeec000088c00000 (points 0x51130000440c0000) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc0000, 0xff000000cc0000, 0xf0f00000c0c0000, 0x3333000000000000, 0x5555000044440000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 8 0xe20d20c20820f10e10d10c10).map (stepNumber 0xffff0000cccc0000 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffff0000cccc0000 target 5 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xff000000cc0000, 0xf0f000000000000, 0xf0f00000c0c0000, 0x3333000000000000, 0x5555000044440000], 1085086035219578880, 3435921408, 1085086035421691904, 3)

def nodeState2 : Position := ([0xf0000000c0000, 0xff000000cc0000, 0xf0f000000000000, 0x3333000000000000, 0x5555000044440000], 4222124651446272, 71776119074586624, 1085086035421691904, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffff0000cccc0000 target 4 nodeState2 :=
  joinSelected (ps := []) (codes := (readCodes 33 0xd18d17d1769c4f369c4b369c4b3d17c33d17d36697697698697e3bd176974984974974d7497d17c33497497c764b34974dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffff0000cccc0000 target 3 [] from True.intro)

def nodeState3 : Position := ([0xf0000000c00000, 0xff000000cc0000, 0xf0f000000000000, 0x3333000000000000, 0x5555000044440000], 67553994423140352, 71776119074586624, 1085086035421691904, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffff0000cccc0000 target 4 nodeState3 :=
  joinSelected (ps := []) (codes := (readCodes 30 0xd18d17d1769c4f369c4b369c4b3d17c33d1749c49cd364dcd17c7ad174dc4d7497497498497c33d17497c76697)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffff0000cccc0000 target 3 [] from True.intro)

def group1_0States : List Position := (readCodes 6 0xa32932a31931b21721).map (stepNumber 0xffff0000cccc0000 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffff0000cccc0000 target 4 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 1 [3107], .cut 1 [3107], .cut 1 [3107], .cut 1 [3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffff0000cccc0000 target 5 nodeState1 :=
  joinSelected (ps := ([nodeState2] ++ ([nodeState3] ++ (group1_0States ++ [])))) (codes := (readCodes 111 0xc74d36d18d1769cd17d17d36d17c7469c69c4d869c4984977a049749769c4974d87a04d7497c33497000d17d17000c33c33497d174974f4e3a4f34b369c69c4b3e3a4b34f469c69c4b3c334b3000d17d17000c33c334b3d17d17000000c764dcd3649c79769c797797d367974dc69c798797d17797c7ae3bc7ac7ad17d17797e3b7977974974974dc0004dc4dc4974977970006977974b3797c7a6bb6b3c7a4b34b37976bb797)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffff0000cccc0000 target 4 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append (show verifiedNodes 0xffff0000cccc0000 target 4 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group1_0 (show verifiedNodes 0xffff0000cccc0000 target 4 [] from True.intro))))

def group0_1States : List Position := (readCodes 8 0xf40e40d40c40d30930530f20).map (stepNumber 0xffff0000cccc0000 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffff0000cccc0000 target 5 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState4 : Position := ([0xcccc0000, 0xf0000000c0000, 0xff000000cc0000, 0xf0f00000c0c0000, 0x3333000000000000, 0x5555000044440000], 4222124651446272, 71776119074586624, 1085086035421691904, 0)

def group4_0States : List Position := (readCodes 2 0x351151).map (stepNumber 0xffff0000cccc0000 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffff0000cccc0000 target 4 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074], .cut 3 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffff0000cccc0000 target 5 nodeState4 :=
  joinSelected (ps := (group4_0States ++ [])) (codes := (readCodes 37 0xc3469cc3369c69c6a069c79cc33d37c33d37d36797797798797e3bc33797797fbb69700069c00069cc33d37c33d374974dc6bb4b34b36bb)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (show verifiedNodes 0xffff0000cccc0000 target 4 [] from True.intro))

def group0_2States : List Position := (readCodes 1 0xd21).map (stepNumber 0xffff0000cccc0000 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffff0000cccc0000 target 5 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 []] (by decide +kernel)

def nodeState5 : Position := ([0xcccc0000, 0xf0000000c00000, 0xff000000cc0000, 0xf0f00000c0c0000, 0x3333000000000000, 0x5555000044440000], 67553994423140352, 71776119074586624, 1085086035421691904, 2)

def group5_0States : List Position := (readCodes 2 0x210110).map (stepNumber 0xffff0000cccc0000 nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xffff0000cccc0000 target 4 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffff0000cccc0000 target 5 nodeState5 :=
  joinSelected (ps := (group5_0States ++ [])) (codes := (readCodes 35 0xc3469cc3369c69c6a069c79cc33d37c33d3749c49cd364dc4dcc7ac334dc4e0d3669cd3669cd37c33d37c334977974b30000004b3)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (show verifiedNodes 0xffff0000cccc0000 target 4 [] from True.intro))

def group0_3States : List Position := (readCodes 21 0xf43e43d43c43f42e42d42c42f32e32d32c32f41e41d41c41f31e31d31c31f21).map (stepNumber 0xffff0000cccc0000 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffff0000cccc0000 target 5 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 5 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 6 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffff0000cccc0000 target 6 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState4] ++ (group0_2States ++ ([nodeState5] ++ (group0_3States ++ [])))))))) (codes := (readCodes 148 0xc74d36c34000c3369c69c000c33d36c33000c7469c69c0004d869c4980004977a049700049769c4970004d87a04d7000497c33497000c76d37c76000c76c33c33000497d374970004dcd3649c00079769c797000797d367970004dc69c798000797c33797000c7ae3bc7a000c7ac33c33000797e3b7970007974974970004dcfbb4dc0004dc497497000797fbb6970004f469c69c0004b3d364b30004b369c69c0004f4d36fa0000000000d170000004974970004b3c764b30004b3497497000000c76c760006bb7977970004b3fb7f970004b37977970006bbfb76b3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffff0000cccc0000 target 5 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffff0000cccc0000 target 5 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xffff0000cccc0000 target 5 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group0_3 (show verifiedNodes 0xffff0000cccc0000 target 5 [] from True.intro))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff0000cccc0000 target 7 :=
  certifiedStarts (mask := 0xaeec000088c00000) (flip := true) (pts := points 0x51130000440c0000) (states := [[0xcccc0000, 0xff000000cc0000, 0xf0f00000c0c0000, 0x3333000000000000, 0x5555000044440000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffff0000cccc0000h7

lemma f_ffff0000cccc0000_7 : LowU true 0xffff0000cccc0000 target 7 := Rowsffff0000cccc0000h7.result

end SixInput128114
