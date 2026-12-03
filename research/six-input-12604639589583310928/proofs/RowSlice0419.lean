import RowSlice0418

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1065_1States : List Position := (readCodes 24 0xb76776765665565465964564963563163b62762362662562862462062761661561461760).map (stepNumber 0xffffffffcccccccc nodeState1065)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1065_1 : verifiedNodes 0xffffffffcccccccc target 7 group1065_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [3139], .cut 6 [4, 3172], .cut 34 [3139], .cut 6 [2052, 3172], .cut 34 [3139], .cut 8 [3139], .cut 8 [3139], .cut 8 [3139, 3107], .cut 184 [3074], .cut 8 [3139], .cut 38 [3075], .cut 80 [3074], .cut 77 [1026], .cut 50 [1026], .cut 50 [1026], .cut 27 [67], .cut 1 [3139, 1059], .cut 27 [3139], .cut 64 [3139], .cut 16 [3106, 3106], .cut 64 [3139], .cut 64 [3139, 3107], .cut 26 [3139], .cut 1 [2, 3172]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1065 : excluded 0xffffffffcccccccc target 8 nodeState1065 :=
  joinSelected (ps := (group1065_0States ++ ([nodeState1066] ++ (group1065_1States ++ [])))) (codes := (readCodes 69 0x1c7864e3a82482369c69c823e3a82386469c69c8230008239270009279270009278230008230000000870000000000000000007970007977970007970000000001d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1065_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1066] from ⟨nodeBound1066, True.intro⟩) (verified_append group1065_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))

def group1064_3States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState1064)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1064_3 : verifiedNodes 0xffffffffcccccccc target 8 group1064_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [3139], .cut 66 [3139], .cut 64 [3139], .cut 64 [3139]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1064 : excluded 0xffffffffcccccccc target 9 nodeState1064 :=
  joinSelected (ps := (group1064_0States ++ (group1064_1States ++ (group1064_2States ++ ([nodeState1065] ++ (group1064_3States ++ [])))))) (codes := (readCodes 152 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c700008782308700086692786600086682382300008792708700000069c69c0000001c71c700000069c69c0000001c71c7000000a2ba2b000000823823000000a2ba2b00000082382300000000028f0000001c71c70007973cf3c70007971c71c70000003cf1cf000797823797000000a2ba2b000000823823000797a2b7970000000004dc00078f00078f0002dc0002dc0002dc0002dc00078f00078f000b8f000b8f0002ab0002ab0002ab0002ab000b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1064_0 (verified_append group1064_1 (verified_append group1064_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1065] from ⟨nodeBound1065, True.intro⟩) (verified_append group1064_3 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro))))))

def group0_8States : List Position := (readCodes 5 0xc52f42e42d42c42).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_8 : verifiedNodes 0xffffffffcccccccc target 9 group0_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 40 [], .cut 1 [], .cut 41 []] (by decide +kernel)

def nodeState1068 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group1068_0States : List Position := (readCodes 25 0xd43c43f62b62762f52b52e52652f61761e61661d61561c61461f60760e60660d60560c60460).map (stepNumber 0xffffffffcccccccc nodeState1068)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1068_0 : verifiedNodes 0xffffffffcccccccc target 8 group1068_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 136 [], .cut 106 [], .cut 36 [], .cut 36 [2144], .cut 35 [], .cut 106 [], .cut 36 [], .cut 106 [], .cut 3 [4], .cut 106 [], .cut 45 [], .cut 96 [], .cut 3 [2052], .cut 15 [1027], .cut 108 [], .cut 194 [], .cut 56 [], .cut 56 [], .cut 106 [], .cut 80 [], .cut 1 [3075], .cut 106 [], .cut 80 [], .cut 24 [1027], .cut 24 [1027]] (by decide +kernel)

def group1068_1States : List Position := (readCodes 6 0xe53d53553c53f43e43).map (stepNumber 0xffffffffcccccccc nodeState1068)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1068_1 : verifiedNodes 0xffffffffcccccccc target 8 group1068_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [1027], .cut 24 [1027], .cut 26 [1027], .cut 27 [3075], .cut 27 [3075], .cut 195 []] (by decide +kernel)

def nodeState1069 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def nodeState1070 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 1077952576, 3435973836, 5787213826776645696, 0)

def group1070_0States : List Position := (readCodes 1 0x140).map (stepNumber 0xffffffffcccccccc nodeState1070)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1070_0 : verifiedNodes 0xffffffffcccccccc target 6 group1070_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093, 3108]] (by decide +kernel)

def nodeState1071 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5050505040404040, 0x55ff55ff44cc44cc], 3689348814960869440, 1077952576, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1071 : excluded 0xffffffffcccccccc target 6 nodeState1071 :=
  joinSelected (ps := []) (codes := (readCodes 75 0xb2ea2c69c82369c1c71c792682369c498498a6ebab49882682349849c926797797b26823797797a23797a6e49879729c78f78f2dc1d878f78f1d81d878f78f1d878f0982dc78f7877871d878f69c9079072eb0a39079070a3b8f9079070a39070a3498907b0790790790fd07907907917)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1070_1States : List Position := (readCodes 1 0x370).map (stepNumber 0xffffffffcccccccc nodeState1070)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1070_1 : verifiedNodes 0xffffffffcccccccc target 6 group1070_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3168]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1070 : excluded 0xffffffffcccccccc target 7 nodeState1070 :=
  joinSelected (ps := (group1070_0States ++ ([nodeState1071] ++ (group1070_1States ++ [])))) (codes := (readCodes 71 0xb2ea2c69c82369c82392792682369c498498a6ebab49882682349849c926797797b2679782b823797797a6e49879729c78f78f2dc1d878f78f1d878f83382378f78f0982dc78f7877871d878f69c0a369c2eb0a39261e70001c7000000797ba7797ba778f1d878f1d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1070_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1071] from ⟨nodeBound1071, True.intro⟩) (verified_append group1070_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1069_0States : List Position := (readCodes 1 0xd50).map (stepNumber 0xffffffffcccccccc nodeState1069)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1069_0 : verifiedNodes 0xffffffffcccccccc target 7 group1069_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 59 [2144]] (by decide +kernel)

def nodeState1072 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 2358021260, 3435973836, 5787213826776645696, 2)

def group1072_0States : List Position := (readCodes 2 0x330130).map (stepNumber 0xffffffffcccccccc nodeState1072)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1072_0 : verifiedNodes 0xffffffffcccccccc target 6 group1072_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [1026], .cut 8 [3074, 1060]] (by decide +kernel)

def nodeState1073 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x55ff55ff44cc44cc], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1073 : excluded 0xffffffffcccccccc target 6 nodeState1073 :=
  joinSelected (ps := []) (codes := (readCodes 75 0xb2e69c82369ca6b8239271c71c769c498498a6ebab82349849892749c926797797b2679782b823797797a6e49879729c78f78f2dc1d878f78f1d878f1d81d878f78f0982dc78f7877871d878f69cb8fb8fe1c1e6b8fb8fd18b8f0a3907907b8f0a6498b8fb87b87797b8f78fb8f78fa5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1072_1States : List Position := (readCodes 1 0x361).map (stepNumber 0xffffffffcccccccc nodeState1072)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1072_1 : verifiedNodes 0xffffffffcccccccc target 6 group1072_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3232, 1153]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1072 : excluded 0xffffffffcccccccc target 7 nodeState1072 :=
  joinSelected (ps := (group1072_0States ++ ([nodeState1073] ++ (group1072_1States ++ [])))) (codes := (readCodes 75 0xb2ea2c69c82369c82392792682369c498498a6ebab49882682349849c926797797b2679782b823797797a6e49879729c78f78f2dc1d878f78f1d878f83382378f78f0982dc78f7877871d878f69cb8fb8fe3a00069ce3a69ce3a1c70004988264988260007970007971d878f1d878f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1072_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1073] from ⟨nodeBound1073, True.intro⟩) (verified_append group1072_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
