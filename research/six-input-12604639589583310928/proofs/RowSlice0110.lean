import RowSlice0109

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff0000cccccccch9

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7), (0xcccccccc,6), (0xcccccc00,6), (0xcc000000cc00cc00,6), (0xccccc0c0,6), (0xf0000000c00cc00,5), (0xc8c8c8c8,6), (0x4c4c00004c4c4c4c,6), (0xeeee0000cccc0000,6), (0x7777000000000000,5), (0x55550000cccc0000,6), (0xff000000cc00cc,6), (0xffff0000c0c0c0c0,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,⟨f_cccccccc_6,⟨f_cccccc00_6,⟨f_cc000000cc00cc00_6,⟨f_ccccc0c0_6,⟨f_f0000000c00cc00_5,⟨f_c8c8c8c8_6,⟨f_4c4c00004c4c4c4c_6,⟨f_eeee0000cccc0000_6,⟨f_7777000000000000_5,⟨f_55550000cccc0000_6,⟨f_ff000000cc00cc_6,⟨f_ffff0000c0c0c0c0_7,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true false 0xffff0000cccccccc target 0x51130000440c8c8c (points 0xaeec000088c04040) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc, 0xcccccccc, 0xff000000cc00cc, 0xf0f00000c0c0c0c, 0x3333000000000000, 0x5555000044444444], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 13 0xf30e30d30c30f20720e20d20520c20f10b10710).map (stepNumber 0xffff0000cccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffff0000cccccccc target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 0 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 0 [], .cut 4 [], .cut 4 []] (by decide +kernel)

def nodeState1 : Position := ([0xcccccccc, 0xff000000cc00cc, 0xf0f00000c0c0c0c, 0x333300000000cccc, 0x5555000044444444], 3689292519746620620, 52428, 3689292519746568192, 1)

def group1_0States : List Position := (readCodes 25 0xc41f31e31d31c31f21e21d21c21f40e40d40c40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffff0000cccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffff0000cccccccc target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 3 []] (by decide +kernel)

def group1_1States : List Position := (readCodes 4 0xc32f41e41d41).map (stepNumber 0xffff0000cccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffff0000cccccccc target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 3 [], .cut 3 [], .cut 4 []] (by decide +kernel)

def nodeState2 : Position := ([0xcccccccc, 0xff000000cc00cc, 0xf0f00000c0c0c0c, 0x333300000000cccc, 0x3f3f00000c0ccccc, 0x5555000044444444], 4557361348124396748, 1085086035421694988, 3689292519746620620, 1)

def group2_0States : List Position := (readCodes 22 0xb54a54954854b43743b42742b32632741641541441b40740340640540840440040).map (stepNumber 0xffff0000cccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffff0000cccccccc target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [68], .cut 1 [1059], .cut 5 [1059], .cut 1 [], .cut 1 [1059], .cut 1 [], .cut 1 [], .cut 1 [1059], .cut 2 [34], .cut 3 [1058], .cut 2 [2082], .cut 3 [1058], .cut 4 [1059], .cut 4 [1059], .cut 1 [2083], .cut 4 [1059], .cut 1 [3107], .cut 4 [1059], .cut 6 [3], .cut 7 [], .cut 7 [], .cut 6 [3075]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffff0000cccccccc target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 72 0x1c71c70007a07a00001c71c70007a07a02dc1c71c7c3369c29cc331c71c72dc69c2dc00000078fc7669c69c0871c708708769c087c761c70c70000004970002dc2dc0870000877970007974dc0004dc4dc0004dc797000797000000000d07000d07d07000d07000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xffff0000cccccccc target 5 [] from True.intro))

def group1_2States : List Position := (readCodes 9 0xe43d43c43f42e42d42c42f32e32).map (stepNumber 0xffff0000cccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xffff0000cccccccc target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 6 [], .cut 7 [], .cut 6 [], .cut 6 [], .cut 8 [], .cut 9 [], .cut 10 []] (by decide +kernel)

def nodeState3 : Position := ([0xcccccccc, 0xff000000cc00cc, 0xf0f00000c0c0c0c, 0x333300000000cccc, 0x4444000044440000, 0x5555000044444444], 4919056694140731392, 3689292519746620620, 6148820867389604932, 3)

def group3_0States : List Position := (readCodes 9 0x442741641541441740640540440).map (stepNumber 0xffff0000cccccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xffff0000cccccccc target 5 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075], .cut 1 [], .cut 1 [3075], .cut 1 [], .cut 2 [2], .cut 3 [3074], .cut 2 [2050], .cut 3 [3074], .cut 4 [1]] (by decide +kernel)

def nodeState4 : Position := ([0xcccccccc, 0xff000000cc00cc, 0xf0f00000c0c0c0c, 0x333300000000cccc, 0x4f4f00004c4c0c0c, 0x5555000044444444], 5714786453436501004, 1085086035421694988, 4919056694140731392, 1)

def group4_0States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffff0000cccccccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffff0000cccccccc target 4 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 11 [1059]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffff0000cccccccc target 5 nodeState4 :=
  joinSelected (ps := (group4_0States ++ [])) (codes := (readCodes 25 0x69c1c769c1c71c729c1c71d81d82dc78f78f69c1c74971c7087000797797000d074b34b3d07)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (show verifiedNodes 0xffff0000cccccccc target 4 [] from True.intro))

def group3_1States : List Position := (readCodes 6 0xb54754943543742642).map (stepNumber 0xffff0000cccccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_1 : verifiedNodes 0xffff0000cccccccc target 5 group3_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2049], .cut 6 [3075], .cut 1 [1027], .cut 9 [], .cut 8 [], .cut 1 [3]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffff0000cccccccc target 6 nodeState3 :=
  joinSelected (ps := (group3_0States ++ ([nodeState4] ++ (group3_1States ++ [])))) (codes := (readCodes 42 0x69c00000078f0870000874970004974970004970870000874dc0004dc7970007977970007974dc0004dcd07000d074b30004b34b30004b3d07000d07)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (verified_append (show verifiedNodes 0xffff0000cccccccc target 5 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group3_1 (show verifiedNodes 0xffff0000cccccccc target 5 [] from True.intro))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffff0000cccccccc target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ (group1_1States ++ ([nodeState2] ++ (group1_2States ++ ([nodeState3] ++ [])))))) (codes := (readCodes 160 0x1d81c71c700078f69c78f00078f1c71c70001d869c1d70004d869c4980000871c708700008769c0870004d81c70c70004972dc09700008778f0870000872dc08700049778f4870004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0007971d8787000c7a78f787000c7a1d81d800079778f78f0007970870870004dc28f08f0004dc08708700079728f2870004f41c71c7000d07d36d07000d071c71c70004f4d36fa00004b378f78f000d07c33d07000d0778fd070004b3c33d17000d070870870004b3c764b30004b3087087000d07c76c07000f0f797f07000d07fb7d07000d07797d07000f0ffb7d0f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append group1_1 (verified_append (show verifiedNodes 0xffff0000cccccccc target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_2 (verified_append (show verifiedNodes 0xffff0000cccccccc target 6 [nodeState3] from ⟨nodeBound3, True.intro⟩) (show verifiedNodes 0xffff0000cccccccc target 6 [] from True.intro))))))

def group0_1States : List Position := (readCodes 25 0xc32f51e51d51c51d41941541f31b31e31d31c31831f21e21d21c21f50e50d50c50d40940540).map (stepNumber 0xffff0000cccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffff0000cccccccc target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 12 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 23 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32).map (stepNumber 0xffff0000cccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffff0000cccccccc target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 3 [], .cut 3 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 6 [], .cut 7 [], .cut 6 [], .cut 6 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffff0000cccccccc target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ (group0_2States ++ []))))) (codes := (readCodes 204 0xc74d36c34000c331c71c7000c33d36c33000c741c71c70004d869c4980000871c708700008769c0870004d81c70c7000087c33087000c76d37c76000c76c33c33000087d370870004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797c33797000c7ae3bc7a000c7ac33c33000797e3b7970007970870870004dc28f08f0004dc08708700079728f2870004f41c71c70004b3d364b30004b31c71c70004f4d36fa0000000000d170000000870870004b3c764b30004b3087087000000c76c760006bb7977970004b3fb7f970004b37977970006bbfb76b30001d81c71c700078f69c78f00078f1c71c70001d869c1d700000000000000078f0870870002dc4970970002dc08708700078f49748700078f0007870001d87977870001d80001d800078f79778f000000000f8f)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffff0000cccccccc target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append group0_2 (show verifiedNodes 0xffff0000cccccccc target 7 [] from True.intro)))))

end Rowsffff0000cccccccch9

end SixInput128114
