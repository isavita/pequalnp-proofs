import RowSlice0086

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsff00ffcccccccch9

def floors : List (Nat × Nat) := [(0xf000f0c000c000,6), (0xcccccccc,6), (0xcccccc00,6), (0xff000000cc,5), (0xf300f3c0c0c0c0,7), (0xf000f0c0c0c0c0,6), (0xccccc0c0,6), (0xfa0000c8c80000,6), (0x300030c0c0c0c0,6), (0xc000cc00,4), (0xc8c8c8c8,6), (0x5f00004c4c0000,5), (0xaa00aa00cc00cc,5), (0x77000044440000,5), (0xaa00aa00880088,4), (0xf000fcc0ccc0c,7), (0xf000fc0ccc0cc,7), (0xc400c400,4), (0xcc88cc88,6), (0x4c004c00,3), (0xcc00cc00,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f000f0c000c000_6,⟨f_cccccccc_6,⟨f_cccccc00_6,⟨f_ff000000cc_5,⟨f_f300f3c0c0c0c0_7,⟨f_f000f0c0c0c0c0_6,⟨f_ccccc0c0_6,⟨f_fa0000c8c80000_6,⟨f_300030c0c0c0c0_6,⟨f_c000cc00_4,⟨f_c8c8c8c8_6,⟨f_5f00004c4c0000_5,⟨f_aa00aa00cc00cc_5,⟨f_77000044440000_5,⟨f_aa00aa00880088_4,⟨f_f000fcc0ccc0c_7,⟨f_f000fc0ccc0cc_7,⟨f_c400c400_4,⟨f_cc88cc88_6,⟨f_4c004c00_3,⟨f_cc00cc00_4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true false 0xff00ffcccccccc target 0x130013440c8c8c (points 0xec00ec88c04040) = true := by decide +kernel
def nodeState0 : Position := ([0xcc00cc00, 0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x33003300000000, 0x55005544444444], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 6 0xd20920c20f10b10710).map (stepNumber 0xff00ffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xff00ffcccccccc target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 []] (by decide +kernel)

def nodeState1 : Position := ([0xcc000000, 0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x33003300000000, 0x55005544444444], 3422552064, 3422604288, 1095216712908, 2)

def group1_0States : List Position := (readCodes 12 0xf30730e30d30530c30d20920520f10b10710).map (stepNumber 0xff00ffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xff00ffcccccccc target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 1 [1091], .cut 1 [1091], .cut 2 [1091], .cut 1 [3139], .cut 2 [1091], .cut 4 [2179], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 5 [2146]] (by decide +kernel)

def nodeState2 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x330033cc000000, 0x55005544444444], 14355446278127616, 3422552064, 14355442855575552, 1)

def group2_0States : List Position := (readCodes 25 0xc31f21e21a21d21921c21f40e40d40c40f30e30d30c30f20e20d20c20f10e10610d10c10410).map (stepNumber 0xff00ffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xff00ffcccccccc target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 6 [1091], .cut 3 [], .cut 3 [], .cut 6 [1091], .cut 6 [1091], .cut 6 [1091], .cut 1 [1091]] (by decide +kernel)

def group2_1States : List Position := (readCodes 12 0xc32f41e41a41d41941c41f31e31a31d31931).map (stepNumber 0xff00ffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xff00ffcccccccc target 5 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1091], .cut 2 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 3 [], .cut 3 [], .cut 3 [], .cut 7 [1059], .cut 3 [], .cut 3 [], .cut 5 [2146, 1088]] (by decide +kernel)

def nodeState3 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x330033cc000000, 0x3f003fcc0c0c0c, 0x55005544444444], 17733197539052556, 4222189277285388, 14355446278127616, 1)

def group3_0States : List Position := (readCodes 2 0x241141).map (stepNumber 0xff00ffcccccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xff00ffcccccccc target 4 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1091, 2115], .cut 1 [2083, 1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xff00ffcccccccc target 5 nodeState3 :=
  joinSelected (ps := (group3_0States ++ [])) (codes := (readCodes 24 0x69c1c769c1c74dc1c749c1c779769c1c769c1c70874dc8661d80000001d81e8c5cc5c1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (show verifiedNodes 0xff00ffcccccccc target 4 [] from True.intro))

def group2_2States : List Position := (readCodes 1 0xe32).map (stepNumber 0xff00ffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_2 : verifiedNodes 0xff00ffcccccccc target 5 group2_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2179, 1088]] (by decide +kernel)

def nodeState4 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x300030c0000000, 0x330033cc000000, 0x55005544444444], 13511008261767168, 4222189277285388, 14355446278127616, 3)

def group4_0States : List Position := (readCodes 4 0x231131230130).map (stepNumber 0xff00ffcccccccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xff00ffcccccccc target 4 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1091], .cut 8 [2146, 3136], .cut 9 [], .cut 1 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xff00ffcccccccc target 5 nodeState4 :=
  joinSelected (ps := (group4_0States ++ [])) (codes := (readCodes 22 0x4dc1c749c1c77a01c77a01c77974980870870c78661d80000001d8c5c000000c5c)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (show verifiedNodes 0xff00ffcccccccc target 4 [] from True.intro))

def group2_3States : List Position := (readCodes 6 0xd43c43f42e42d42c42).map (stepNumber 0xff00ffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_3 : verifiedNodes 0xff00ffcccccccc target 5 group2_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [1091], .cut 11 [1059], .cut 10 [1091], .cut 10 [1091], .cut 12 [], .cut 13 [1059]] (by decide +kernel)

def nodeState5 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x22002288000000, 0x330033cc000000, 0x55005544444444], 9570297518751744, 14355446278127616, 23925739237950532, 2)

def group5_0States : List Position := (readCodes 2 0x231131).map (stepNumber 0xff00ffcccccccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xff00ffcccccccc target 4 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 1 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xff00ffcccccccc target 5 nodeState5 :=
  joinSelected (ps := (group5_0States ++ [])) (codes := (readCodes 15 0x79869c4dc0878668660871d80000001d80a3c5cc5c0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (show verifiedNodes 0xff00ffcccccccc target 4 [] from True.intro))

def group2_4States : List Position := (readCodes 1 0xf43).map (stepNumber 0xff00ffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_4 : verifiedNodes 0xff00ffcccccccc target 5 group2_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xff00ffcccccccc target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ (group2_1States ++ ([nodeState3] ++ (group2_2States ++ ([nodeState4] ++ (group2_3States ++ ([nodeState5] ++ (group2_4States ++ []))))))))) (codes := (readCodes 160 0x4dc69c7980007971c71c700079769c7970004dc1c71c70004d869c4980000871c708700008769c0870004d81c70c70000874dc0870008667976970008664dc4dc0000877970870001d81c71c700000069c69c0000001c71c70001d869c1d70001d88231d80000007977970000008237870001d87977870001d80870870000004970970000000870870001d8497487000c5c1c71c70000a39260a30000a31c71c7000c5c926c1c0000a3797797000c5c823c5c000c5c7979070000a38239070001e8087087000c5c866c5c000c5c0870870001e8866c60000c5c1d81d80000a30000a30000a31d81d8000c5c00085c)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append group2_1 (verified_append (show verifiedNodes 0xff00ffcccccccc target 5 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group2_2 (verified_append (show verifiedNodes 0xff00ffcccccccc target 5 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group2_3 (verified_append (show verifiedNodes 0xff00ffcccccccc target 5 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group2_4 (show verifiedNodes 0xff00ffcccccccc target 5 [] from True.intro)))))))))

def group1_1States : List Position := (readCodes 25 0xc32f51e51d51c51d41941541f31e31d31c31f21e21621d21c21421f50e50d50c50d40940540).map (stepNumber 0xff00ffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xff00ffcccccccc target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 1 [1091], .cut 1 [1091], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 6 [1091]] (by decide +kernel)

def group1_2States : List Position := (readCodes 25 0xf53e53d53c53f43e43d43c43f52e52a52d52952c52f42e42a42d42942c42f32e32a32d32932).map (stepNumber 0xff00ffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xff00ffcccccccc target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 3 [], .cut 6 [1091], .cut 6 [1091], .cut 6 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 3 [], .cut 3 [], .cut 3 [], .cut 7 [], .cut 3 [], .cut 3 [], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 10 [1091], .cut 11 [], .cut 10 [1091], .cut 10 [1091]] (by decide +kernel)

def group1_3States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xff00ffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_3 : verifiedNodes 0xff00ffcccccccc target 6 group1_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1091], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xff00ffcccccccc target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ (group1_2States ++ (group1_3States ++ [])))))) (codes := (readCodes 192 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c70000878230870008669278660008668238230000879270870001d81c71c700000069c69c0000001c71c70001d869c1d70001d88231d8000000c338330000008238230001d8c331d80001d80870870000004970970000000870870001d84974870000e41c71c70000a39260a30000a31c71c70000e49260e30000000009070001e80870870000a38660a30000a30870870001e88661e40004b31d81d80000a30000a30000a31d81d80004b30004a30004dc69c7980007971c71c700079769c7970004dc1c71c70000000000000007970006970004dc0870870004dc0004dc0007970870870000000007870000000006b3)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xff00ffcccccccc target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append group1_2 (verified_append group1_3 (show verifiedNodes 0xff00ffcccccccc target 6 [] from True.intro))))))

end Rowsff00ffcccccccch9

end SixInput128114
