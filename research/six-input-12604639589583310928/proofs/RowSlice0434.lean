import RowSlice0433

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1154_1States : List Position := (readCodes 11 0xb61861751a51951551a41941a31931b21).map (stepNumber 0xffffffffcccccccc nodeState1154)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1154_1 : verifiedNodes 0xffffffffcccccccc target 6 group1154_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074, 2054, 1120], .cut 9 [3074, 2054, 1120], .cut 136 [1061], .cut 59 [1056], .cut 12 [2053, 1088], .cut 1 [3074, 2054, 1127], .cut 16 [3073, 2053], .cut 62 [1061], .cut 1 [3074, 2054], .cut 62 [1061], .cut 18 [3232, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1154 : excluded 0xffffffffcccccccc target 7 nodeState1154 :=
  joinSelected (ps := (group1154_0States ++ ([nodeState1155] ++ (group1154_1States ++ [])))) (codes := (readCodes 192 0x86469c69c823bb082382369c69c864bb08634d869c498bab926498bab69c69c4d89264d8bab8238234d89274d84d88234d8bab9279234dc92649c79769c7977979267974dc69c4dc7978237974dca2b4dc4dc8234dc797a2b7977974d87974dcbab4dc4dc4d84d8797bab7971d89261d878f69c78f78f92678f1d869c1d878f82378f1d8c331d81d88231d878fc3378f78f86678f2dc4d80d82dc8662dc78f4d878f78fba77871d87977871d8ba71d878f79778f00069c69cb8f926b8fb8f69cb8f000926926b8f000b8f000823823000000907b8f4d8b8f0008668660004d84d8b8f866b8fb8f797b87000ba7b87000797797b8fba7b8f00078f78fb8fa7ab8fb8f78f78f000a7aa7a00069c69c00092692600069c69c000926926000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1154_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1155] from ⟨nodeBound1155, True.intro⟩) (verified_append group1154_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1131_3States : List Position := (readCodes 17 0xc32f61b61e61d61c61861f60b60e60a60d60960c60860d50950).map (stepNumber 0xffffffffcccccccc nodeState1131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1131_3 : verifiedNodes 0xffffffffcccccccc target 7 group1131_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3073, 2053], .cut 16 [3073, 2053], .cut 26 [], .cut 26 [2053], .cut 1 [1029], .cut 36 [1088, 6], .cut 1 [2053], .cut 26 [2053], .cut 26 [], .cut 26 [2053], .cut 62 [], .cut 62 [], .cut 36 [1088, 6], .cut 26 [2053], .cut 18 [3232], .cut 18 [3232], .cut 3 [3074, 2054]] (by decide +kernel)

def nodeState1157 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group1157_0States : List Position := (readCodes 3 0x240140040).map (stepNumber 0xffffffffcccccccc nodeState1157)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1157_0 : verifiedNodes 0xffffffffcccccccc target 6 group1157_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3074, 2054], .cut 0 [1124], .cut 0 []] (by decide +kernel)

def nodeState1158 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00404040, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589747171392, 2358021260, 72057589756382412, 3)

def group1158_0States : List Position := (readCodes 1 0x131).map (stepNumber 0xffffffffcccccccc nodeState1158)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1158_0 : verifiedNodes 0xffffffffcccccccc target 5 group1158_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1158 : excluded 0xffffffffcccccccc target 6 nodeState1158 :=
  joinSelected (ps := (group1158_0States ++ [])) (codes := (readCodes 81 0x82469c82369c49849869c4d84d88668234d81c71c792669c823e3b823e3b8664d808708749c49c7987984dc82b8234dc4d84dc4d8a66797797ba74dc1d829c9261d81d88338231d80d80d82dc1d878f78f0001d80dc1d81d83d869cb8fb8ffa0907b8f8664d8b8f6bbb8fb8f0a3b87b874dcb8f1d8b8fb8f6bb)) (by decide) (by decide) (by decide +kernel) (verified_append group1158_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1157_1States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffffffffcccccccc nodeState1157)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1157_1 : verifiedNodes 0xffffffffcccccccc target 6 group1157_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3074, 2054], .cut 7 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1157 : excluded 0xffffffffcccccccc target 7 nodeState1157 :=
  joinSelected (ps := (group1157_0States ++ ([nodeState1158] ++ (group1157_1States ++ [])))) (codes := (readCodes 60 0x82469c82369c49849869c4d84d88668234d892669c92669c823e3b823e3b4d8fbb4d8fbb92669c92669c82382b823a234d8ba34d8a667971d869c9261d81d88338231d80d80d88661d878fba71d8000b8fb8f000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1157_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1158] from ⟨nodeBound1158, True.intro⟩) (verified_append group1157_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1131_4States : List Position := (readCodes 15 0xc43f62e62d62c62f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState1131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1131_4 : verifiedNodes 0xffffffffcccccccc target 7 group1131_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3074, 2054], .cut 3 [3074, 2054], .cut 6 [3074, 2054], .cut 13 [2, 2054], .cut 6 [3074, 2054], .cut 6 [3074, 2054], .cut 48 [3074, 2054], .cut 48 [3074, 2054], .cut 19 [3074, 2054], .cut 48 [3074, 2054], .cut 33 [3074, 2054], .cut 73 [], .cut 15 [3074, 2054], .cut 34 [2112, 2054], .cut 50 [3074, 2054]] (by decide +kernel)

def nodeState1159 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group1159_0States : List Position := (readCodes 7 0x65251151350250150050).map (stepNumber 0xffffffffcccccccc nodeState1159)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1159_0 : verifiedNodes 0xffffffffcccccccc target 6 group1159_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [69], .cut 27 [1091], .cut 27 [], .cut 8 [3141], .cut 9 [3074, 2054], .cut 12 [2053, 2182], .cut 1 [3074, 2054]] (by decide +kernel)

def nodeState1160 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group1160_0States : List Position := (readCodes 3 0x141340140).map (stepNumber 0xffffffffcccccccc nodeState1160)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1160_0 : verifiedNodes 0xffffffffcccccccc target 5 group1160_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1091, 2112], .cut 161 [3108], .cut 9 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1160 : excluded 0xffffffffcccccccc target 6 nodeState1160 :=
  joinSelected (ps := (group1160_0States ++ [])) (codes := (readCodes 24 0x69c82369c8244d88234d88667977974dc82b78f1d81d878f907907000b0f000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group1160_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1159 : excluded 0xffffffffcccccccc target 7 nodeState1159 :=
  joinSelected (ps := (group1159_0States ++ ([nodeState1160] ++ []))) (codes := (readCodes 44 0x82469c82369c69cb2e69cb2e82300082300049849869c4d84d88668234d8bab49c49c9264dc4dc82b8234dc7974d84dc78f1d81d878fb8f000000b8f000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1159_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1160] from ⟨nodeBound1160, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group1131_5States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState1131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1131_5 : verifiedNodes 0xffffffffcccccccc target 7 group1131_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3074, 2054]] (by decide +kernel)

def nodeState1161 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group1161_0States : List Position := (readCodes 6 0x241141340240140040).map (stepNumber 0xffffffffcccccccc nodeState1161)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1161_0 : verifiedNodes 0xffffffffcccccccc target 6 group1161_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [69], .cut 9 [3074, 2054], .cut 12 [2053], .cut 50 [3141], .cut 9 [3074, 2054], .cut 12 [2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1161 : excluded 0xffffffffcccccccc target 7 nodeState1161 :=
  joinSelected (ps := (group1161_0States ++ [])) (codes := (readCodes 42 0x82469c82369c49849869c4d84d88668234d869c92669c926a2b823a2b823bab92679779769c797a2b8237974dc78f2dc2dc78fb8f000000b8f000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1161_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1131_6States : List Position := (readCodes 5 0xc63f53e53d53c53).map (stepNumber 0xffffffffcccccccc nodeState1131)

end Rowsffffffffcccccccch11

end SixInput128114
