import RowSlice0077

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowscccccccccccch8

def floors : List (Nat × Nat) := [(0xcccccccc,6), (0x4400cc00cc00,6), (0xcccc0c0ccccc,7), (0xccccc0c0,6), (0xc0c00000cccc,5), (0x4444cccc4444,7), (0x44440000cccc,5), (0xcccc0000cccc,5), (0xc400c400c400,6), (0x4c4c4c4c4c4c,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccccccc_6,⟨f_4400cc00cc00_6,⟨f_cccc0c0ccccc_7,⟨f_ccccc0c0_6,⟨f_c0c00000cccc_5,⟨f_4444cccc4444_7,⟨f_44440000cccc_5,⟨f_cccc0000cccc_5,⟨f_c400c400c400_6,⟨f_4c4c4c4c4c4c_7,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xcccccccccccc target 0x8ccc88c04040 (points 0x4000440c8c8c) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc0000, 0xcccccccc, 0xcc00cc00cc, 0xc0c0c0c0c0c, 0x444444444444], 0, 0, 0, 0)

def nodeState1 : Position := ([0xcccc, 0xcccc0000, 0xcc00cc00cc, 0xc0c0c0c0c0c, 0x444444444444], 52428, 3435921408, 3435973836, 3)

def group1_0States : List Position := (readCodes 4 0xc20d10910510).map (stepNumber 0xcccccccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xcccccccccccc target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [3170]] (by decide +kernel)

def nodeState2 : Position := ([0xcccc, 0xcccc0000, 0xcc00cccccc, 0xc0c0c0c0c0c, 0x444444444444], 876186750156, 52428, 876186697932, 1)

def group2_0States : List Position := (readCodes 4 0xb31831b20720).map (stepNumber 0xcccccccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xcccccccccccc target 4 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3139], .cut 1 [3170], .cut 2 [3203, 1120], .cut 3 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xcccccccccccc target 5 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 99 0x4d869c4980871c708708769c0874d81c70c74dc1c71c779769c7977971c71c74dc69c7987970870874dcbab4dc4dc087087797bab6974e469c69c4a31c71c74a369c69c4e41c71c70004974974a30870874a34974970000870876ab7977974a3ba7b974a37977976abba76a30e41c71c70a369c69c0a31c71c70e469c69c1e80870870a34974970a30870871e8497497000000b87)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xcccccccccccc target 4 [] from True.intro))

def group1_1States : List Position := (readCodes 25 0xe41d41c41f31b31e31d31c31831f21e21d21c21f40e40d40c40f30e30d30c30f20720e20d20).map (stepNumber 0xcccccccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xcccccccccccc target 5 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 3 [], .cut 4 [], .cut 3 [], .cut 3 [], .cut 5 [3203], .cut 5 [3203], .cut 5 [3203], .cut 6 [], .cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 2 [3203], .cut 2 [3203], .cut 2 [3203], .cut 2 [3203], .cut 3 [], .cut 3 [], .cut 7 [], .cut 5 [3203], .cut 5 [3203]] (by decide +kernel)

def group1_2States : List Position := (readCodes 13 0xf43e43d43c43f42e42d42c42f32e32d32c32f41).map (stepNumber 0xcccccccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xcccccccccccc target 5 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3203], .cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 1 [3170], .cut 8 [3170], .cut 8 [3170], .cut 8 [3170], .cut 9 [3203]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xcccccccccccc target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ (group1_2States ++ []))))) (codes := (readCodes 148 0x4d869c4980000871c708700008769c0870004d81c70c70004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0007970870870004dc28f08f0004dc08708700079728f2870004e469c69c0004a31c71c70004a369c69c0004e41c71c70000004974970004a30870870004a34974970000000870870006ab7977970004a3ba7b970004a37977970006abba76a30000e41c71c7000b8f69cb8f000b8f1c71c70000e469c69c000b8f0870870000a34974970000a3087087000b8f497b8f000b8f000b870000a3797b870000a30000a3000b8f797b8f00000000078f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xcccccccccccc target 5 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append group1_2 (show verifiedNodes 0xcccccccccccc target 5 [] from True.intro)))))

def group0_0States : List Position := (readCodes 25 0xe41d41c41f31e31d31c31f21e21d21c21f40e40d40c40f30e30d30c30f20e20d20c20f10b10).map (stepNumber 0xcccccccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xcccccccccccc target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 7 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def group0_1States : List Position := (readCodes 13 0xf43e43d43c43f42e42d42c42f32e32d32c32f41).map (stepNumber 0xcccccccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xcccccccccccc target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 9 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xcccccccccccc target 7 nodeState0 :=
  joinSelected (ps := ([nodeState1] ++ (group0_0States ++ (group0_1States ++ [])))) (codes := (readCodes 148 0x4d869c4980000871c708700008769c0870004d81c70c70004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0007970870870004dc28f08f0004dc08708700079728f2870000e41c71c7000b8fbb0b8f000b8f1c71c70000e4bb00e3000b8f0870870000a3bab0a30000a3087087000b8fbabb8f000b8f797b870000a3ba7b870000a3797797000b8fba7b8f0001d869c1d700078f1c71c700078f69c78f0001d81c71c700078f4974870002dc0870870002dc49709700078f08708700078f79778f0001d8ba71d80001d879778700078fba77870000000004a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xcccccccccccc target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_0 (verified_append group0_1 (show verifiedNodes 0xcccccccccccc target 6 [] from True.intro))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xcccccccccccc target 8 :=
  certifiedStarts (mask := 0x8ccc88c04040) (flip := true) (pts := points 0x4000440c8c8c) (states := [[0xcccc0000, 0xcccccccc, 0xcc00cc00cc, 0xc0c0c0c0c0c, 0x444444444444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowscccccccccccch8

lemma f_cccccccccccc_8 : LowU true 0xcccccccccccc target 8 := Rowscccccccccccch8.result

end SixInput128114
