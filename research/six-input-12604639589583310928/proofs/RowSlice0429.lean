import RowSlice0428

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1124 : excluded 0xffffffffcccccccc target 6 nodeState1124 :=
  joinSelected (ps := []) (codes := (readCodes 27 0xb2ea2c69c82369c1c71c792682369c498498a6ebab49882682349849c29c78f78f2dc69c9079072eb)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def nodeState1125 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5050505040404040, 0x5500550044004400], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group1125_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState1125)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1125_0 : verifiedNodes 0xffffffffcccccccc target 5 group1125_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [3074, 6, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1125 : excluded 0xffffffffcccccccc target 6 nodeState1125 :=
  joinSelected (ps := (group1125_0States ++ [])) (codes := (readCodes 30 0x92669c00069c82369ca2b69c1c71c79268234986a069c498bab4988268234987971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group1125_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1121_2States : List Position := (readCodes 12 0xb65765754654554454a63663963463953553).map (stepNumber 0xffffffffcccccccc nodeState1121)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1121_2 : verifiedNodes 0xffffffffcccccccc target 6 group1121_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088], .cut 27 [2117, 1088], .cut 26 [5, 1088], .cut 27 [2117, 1088], .cut 26 [5, 1088], .cut 26 [5, 1088], .cut 64 [3074, 6, 1120], .cut 16 [3073, 5], .cut 64 [3074, 6, 1120], .cut 72 [2112, 1088], .cut 26 [5, 1088], .cut 26 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1121 : excluded 0xffffffffcccccccc target 7 nodeState1121 :=
  joinSelected (ps := (group1121_0States ++ ([nodeState1122] ++ (group1121_1States ++ ([nodeState1123] ++ ([nodeState1124] ++ ([nodeState1125] ++ (group1121_2States ++ [])))))))) (codes := (readCodes 231 0x926864e3a82482369c69c823e3a82386469c69c82300082392700092792700092782300082300000049800069c69c4d80004d8000000bab4d88234d88669278668668238234d89274d84dc00049c79769c7977970007974dc69c4dc4dc0004dc7970007977970007974dc0004dc4dc8234dc797a2b7977978237974dca2b4dc7974d87974dca6e4dc4dc4d84d8797a6e7971d80001d878f69c78f78f00078f1d869c1d81d80001d878f00078f78f00078f1d80001d81d88231d878fc3378f78f82378f1d8c331d878f86678f2dc4d80d82dc8662dc78f4d878f78fba77871d87977871d8ba71d878f79778f0e469c69c907e3a90790769c9070e4e3a0e30a30000a39070009079070009070a30000a30a3000b8f9078239079070009070a38230a39074d89070a38660a30a34d84d8907866907b0f797b07907ba7907907797907b0fba790fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group1121_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1122] from ⟨nodeBound1122, True.intro⟩) (verified_append group1121_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1123] from ⟨nodeBound1123, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1124] from ⟨nodeBound1124, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1125] from ⟨nodeBound1125, True.intro⟩) (verified_append group1121_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group1118_2States : List Position := (readCodes 22 0x463772572762662562462761a61661261961561161b70770370b60760360950550).map (stepNumber 0xffffffffcccccccc nodeState1118)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1118_2 : verifiedNodes 0xffffffffcccccccc target 7 group1118_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [3074], .cut 16 [3073, 5], .cut 36 [1093], .cut 72 [2112], .cut 26 [3077], .cut 26 [3077], .cut 18 [], .cut 26 [3077], .cut 18 [], .cut 18 [], .cut 18 [], .cut 62 [], .cut 62 [], .cut 62 [3074], .cut 72 [2112], .cut 33 [3074, 6], .cut 73 [], .cut 62 [], .cut 34 [2112, 6], .cut 73 [2112], .cut 34 [2112, 6], .cut 8 [3074, 6]] (by decide +kernel)

def nodeState1126 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x50ff50ff40cc40cc, 0x5555555544444444], 5836472699329462476, 71777214291247308, 5787213826776645696, 1)

def group1126_0States : List Position := (readCodes 1 0x360).map (stepNumber 0xffffffffcccccccc nodeState1126)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1126_0 : verifiedNodes 0xffffffffcccccccc target 6 group1126_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 104 [1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1126 : excluded 0xffffffffcccccccc target 7 nodeState1126 :=
  joinSelected (ps := (group1126_0States ++ [])) (codes := (readCodes 38 0x92669c92669c82469c82369ca2b823823a2b49849869c4d8a6e4d84d8bab4d88668234d892679779769c4dc2dc78f78f2dc2ab0a30a32ab000)) (by decide) (by decide) (by decide +kernel) (verified_append group1126_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1118_3States : List Position := (readCodes 1 0x663).map (stepNumber 0xffffffffcccccccc nodeState1118)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1118_3 : verifiedNodes 0xffffffffcccccccc target 7 group1118_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 184 [3074, 6]] (by decide +kernel)

def nodeState1127 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1127_0States : List Position := (readCodes 6 0x261161360260160060).map (stepNumber 0xffffffffcccccccc nodeState1127)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1127_0 : verifiedNodes 0xffffffffcccccccc target 6 group1127_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3074, 6], .cut 8 [3074], .cut 8 [], .cut 9 [], .cut 9 [3074, 6], .cut 62 []] (by decide +kernel)

def nodeState1128 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

def group1128_0States : List Position := (readCodes 2 0x360160).map (stepNumber 0xffffffffcccccccc nodeState1128)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1128_0 : verifiedNodes 0xffffffffcccccccc target 5 group1128_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3074, 1026], .cut 9 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1128 : excluded 0xffffffffcccccccc target 6 nodeState1128 :=
  joinSelected (ps := (group1128_0States ++ [])) (codes := (readCodes 24 0x69c82482369c4d88668234d84dc82b7977971d878f78f1d80a38231e60a3000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group1128_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1127_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState1127)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1127_1 : verifiedNodes 0xffffffffcccccccc target 6 group1127_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074, 6]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1127 : excluded 0xffffffffcccccccc target 7 nodeState1127 :=
  joinSelected (ps := (group1127_0States ++ ([nodeState1128] ++ (group1127_1States ++ [])))) (codes := (readCodes 35 0xb2e82469c82369c82300000082349849869c4d8bab4d88668234d849c49c9264dc7971d878f78f1d80a30000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1127_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1128] from ⟨nodeBound1128, True.intro⟩) (verified_append group1127_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState1129 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group1129_0States : List Position := (readCodes 1 0x370).map (stepNumber 0xffffffffcccccccc nodeState1129)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1129_0 : verifiedNodes 0xffffffffcccccccc target 6 group1129_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3168]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1129 : excluded 0xffffffffcccccccc target 7 nodeState1129 :=
  joinSelected (ps := (group1129_0States ++ [])) (codes := (readCodes 28 0xb2ea2c69c82369c82392792682369c498498a6ebab49882682349849c29c78f78f2dc69c0a369c2eb000)) (by decide) (by decide) (by decide +kernel) (verified_append group1129_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState1130 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group1130_0States : List Position := (readCodes 3 0x176370170).map (stepNumber 0xffffffffcccccccc nodeState1130)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1130_0 : verifiedNodes 0xffffffffcccccccc target 6 group1130_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3074, 3108], .cut 68 [3074], .cut 41 [3074, 6]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
