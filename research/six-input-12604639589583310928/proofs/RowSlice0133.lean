import RowSlice0132

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowscccc00cccccc00cch7

def floors : List (Nat × Nat) := [(0x44440000cccc0000,5), (0xcccc00c0,5), (0xcc000000cccc0000,5), (0xcc0000cccc0000cc,6), (0xc8c800c8,5), (0x4c4c00004c4c0000,5), (0xccc000c0ccc000c0,6), (0x44000000cc880088,5), (0x4444000044440000,3), (0xccc00cc,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_44440000cccc0000_5,⟨f_cccc00c0_5,⟨f_cc000000cccc0000_5,⟨f_cc0000cccc0000cc_6,⟨f_c8c800c8_5,⟨f_4c4c00004c4c0000_5,⟨f_ccc000c0ccc000c0_6,⟨f_44000000cc880088_5,⟨f_4444000044440000_3,⟨f_ccc00cc_4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xcccc00cccccc00cc target 0x8ccc00cc88c00040 (points 0x40000000440c008c) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc00cc, 0xcc000000cc, 0xcc00cc00cc00cc, 0xc0c000c0c0c000c, 0x4444004444440044], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 22 0xc31f21b21721f40e40d40c40f30e30d30c30f20e20d20c20f10e10610d10c10410).map (stepNumber 0xcccc00cccccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xcccc00cccccc00cc target 5 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xcccc00cc, 0xcc00cc00cc00cc, 0xc0c000c0c0c000c, 0xc0c00cc0c0c00cc, 0x4444004444440044], 868069704551104716, 876173328588, 868068879917383692, 1)

def nodeState2 : Position := ([0xc0c00cc, 0xcc00cc00cc00cc, 0xc0c000c0c0c000c, 0x4444004444440044], 202113228, 3435921612, 868069704551104716, 0)

def group2_0States : List Position := (readCodes 2 0xb32832).map (stepNumber 0xcccc00cccccc00cc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xcccc00cccccc00cc target 3 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1059], .cut 5 [35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xcccc00cccccc00cc target 4 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 72 0x69c69c0871c708708769c0870001c70c70dc1c71c779769c7977971c71c70dc69c7987970870870dc7bb0dc0dc0870877977bb6871d81c71c70a37a07a00a31c71c71d87a01d71d80870870a37bb0970a30870871d87bb1d86bb0dc7871d87977871d80dc1d86bb797797)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xcccc00cccccc00cc target 3 [] from True.intro))

def group1_0States : List Position := (readCodes 1 0x430).map (stepNumber 0xcccc00cccccc00cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xcccc00cccccc00cc target 4 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1059]] (by decide +kernel)

def nodeState3 : Position := ([0xc0c00cc, 0xcc00cc00cc00cc, 0xc0c000c0c0c000c, 0xc0c00cc0c0c00cc, 0x4444004444440044], 202113228, 3435921612, 868069704551104716, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xcccc00cccccc00cc target 4 nodeState3 :=
  joinSelected (ps := []) (codes := (readCodes 34 0x1c77a01c77a069c0870870c77bb1c77971c77987970dc0dc7970870dc0876871c77a01c77a01d80870a30871e40dc7970dc797)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xcccc00cccccc00cc target 3 [] from True.intro)

def group1_1States : List Position := (readCodes 12 0xa43943b42842b32732631431621421b30630).map (stepNumber 0xcccc00cccccc00cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xcccc00cccccc00cc target 4 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1059], .cut 1 [1059], .cut 6 [1059], .cut 6 [1059], .cut 3 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 4 [1059], .cut 5 [], .cut 5 [], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xcccc00cccccc00cc target 5 nodeState1 :=
  joinSelected (ps := ([nodeState2] ++ (group1_0States ++ ([nodeState3] ++ (group1_1States ++ []))))) (codes := (readCodes 75 0x1d81c71c70007a07a00001c71c71d87a01d700069c69c0871c708708769c0870001c70c70000000970dc1c71c779769c7977971c71c70dc69c7987971d87870dc0007870dc1d81d87970007977970870870dc0000dc0dc0870877970006870001d81d80a30000a30a31d81d8000000000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xcccc00cccccc00cc target 4 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_0 (verified_append (show verifiedNodes 0xcccc00cccccc00cc target 4 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group1_1 (show verifiedNodes 0xcccc00cccccc00cc target 4 [] from True.intro)))))

def group0_1States : List Position := (readCodes 5 0xc41f31e31a31d31).map (stepNumber 0xcccc00cccccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xcccc00cccccc00cc target 5 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState4 : Position := ([0xcccc00cc, 0xcc00cc00cc00cc, 0xc0c000c0c0c000c, 0x4444004444440044, 0x444400cc444400cc], 4919057570314059980, 876173328588, 4919056986198507588, 1)

def group4_0States : List Position := (readCodes 12 0xb43743742542732532641441631431640440).map (stepNumber 0xcccc00cccccc00cc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xcccc00cccccc00cc target 4 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1027], .cut 0 [], .cut 7 [3075], .cut 8 [], .cut 3 [], .cut 3 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xcccc00cccccc00cc target 5 nodeState4 :=
  joinSelected (ps := (group4_0States ++ [])) (codes := (readCodes 75 0x69c4d80000d80871d80870870000874d81d81d84d80004d80871c70870870000874d81c70c74dc1d81d87870007877871d87874dc0004dc4dc1c71c77870007877871c71c74dc0004dc7870870874dcfbb4dc4dc087087787fbb6874f41d81d80a30000a30a31d81d84f40004e4)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (show verifiedNodes 0xcccc00cccccc00cc target 4 [] from True.intro))

def group0_2States : List Position := (readCodes 11 0xe42d42c42f32e32d32c32f41e41a41d41).map (stepNumber 0xcccc00cccccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xcccc00cccccc00cc target 5 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 6 [], .cut 9 [], .cut 6 [], .cut 6 [], .cut 7 [], .cut 8 [], .cut 8 []] (by decide +kernel)

def nodeState5 : Position := ([0xcccc00cc, 0xcc000000cc, 0xcc00cc00cc00cc, 0xc0c000c0c0c000c, 0x4400000044000000, 0x4444004444440044], 4899916395719950336, 57421771435671756, 4919056986198507588, 3)

def group5_0States : List Position := (readCodes 1 0x141).map (stepNumber 0xcccc00cccccc00cc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xcccc00cccccc00cc target 4 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1026]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xcccc00cccccc00cc target 5 nodeState5 :=
  joinSelected (ps := (group5_0States ++ [])) (codes := (readCodes 15 0x69c4980870870c7087fbbfbb0877970000a36bb6bb0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (show verifiedNodes 0xcccc00cccccc00cc target 4 [] from True.intro))

def group0_3States : List Position := (readCodes 4 0xf43e43d43c43).map (stepNumber 0xcccc00cccccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xcccc00cccccc00cc target 5 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 5 [], .cut 5 [], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xcccc00cccccc00cc target 6 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState4] ++ (group0_2States ++ ([nodeState5] ++ (group0_3States ++ [])))))))) (codes := (readCodes 148 0x4d869c4980000871c708700008769c0870004d81c70c70004dc1c71c700079769c7970007971c71c70004dc69c7980007970870870004dcfbb4dc0004dc087087000797fbb6970001d81c71c700000069c69c0000001c71c70001d869c1d70001d80870870000004970970000000870870001d84974870000000007870000e41c71c70000a3fc00a30000a31c71c70000e4fc0fa00001e80870870000a3fbb0a30000a30870870001e8fbb1e40006bb7977970000a3fb7f970000a37977970006bbfb76b30004b31d81d80000a30000a30000a31d81d80004b30004a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xcccc00cccccc00cc target 5 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xcccc00cccccc00cc target 5 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xcccc00cccccc00cc target 5 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group0_3 (show verifiedNodes 0xcccc00cccccc00cc target 5 [] from True.intro))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xcccc00cccccc00cc target 7 :=
  certifiedStarts (mask := 0x8ccc00cc88c00040) (flip := true) (pts := points 0x40000000440c008c) (states := [[0xcccc00cc, 0xcc000000cc, 0xcc00cc00cc00cc, 0xc0c000c0c0c000c, 0x4444004444440044]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowscccc00cccccc00cch7

lemma f_cccc00cccccc00cc_7 : LowU true 0xcccc00cccccc00cc target 7 := Rowscccc00cccccc00cch7.result

end SixInput128114
