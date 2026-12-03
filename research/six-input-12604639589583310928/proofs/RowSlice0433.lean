import RowSlice0432

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState1150 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x33ff33ff8ccc8ccc, 0x5555555544444444], 3746770587667434700, 71777214291247308, 3689348816240938124, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1150 : excluded 0xffffffffcccccccc target 6 nodeState1150 :=
  joinSelected (ps := []) (codes := (readCodes 36 0x69cbb069cbb069c8231c71c7a2b49849869c4d8bab4d84d8bab0870874d892349c49c9264dc7978234dc78f1d81d878fb8f1e61e6b8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1136_6States : List Position := (readCodes 1 0xe42).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_6 : verifiedNodes 0xffffffffcccccccc target 6 group1136_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1151 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x330033008c008c00, 0x333333338c8c8c8c, 0x5555555544444444], 3674993373376187392, 71777214291247308, 3689348816240938124, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1151 : excluded 0xffffffffcccccccc target 6 nodeState1151 :=
  joinSelected (ps := []) (codes := (readCodes 34 0x69c8231c71c769c92669c926a2b49849869c4d80870874d89234d8a6ea6e4d892679779769c4dc78f2dc2dc78fb8f3ee3eeb8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1136_7States : List Position := (readCodes 1 0xc52).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_7 : verifiedNodes 0xffffffffcccccccc target 6 group1136_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1152 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1152 : excluded 0xffffffffcccccccc target 6 nodeState1152 :=
  joinSelected (ps := []) (codes := (readCodes 32 0x69ca6c823823a6c8248231c71c7a6e4d84d8a6e498498bab4d80870874d89234dc9267972dc78f78f2dc3eeb8fb8f3ee)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1136_8States : List Position := (readCodes 1 0xe52).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_8 : verifiedNodes 0xffffffffcccccccc target 6 group1136_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1153 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1153 : excluded 0xffffffffcccccccc target 6 nodeState1153 :=
  joinSelected (ps := []) (codes := (readCodes 30 0x69c8248231c71c7823a2ba2b823498498bab4d84d8babbab4d80870874d89237971d878f78f1d81e6b8fb8f1e6)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1136_9States : List Position := (readCodes 12 0xf54e54d54c54f53e53d53c53f43e43d43c43).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_9 : verifiedNodes 0xffffffffcccccccc target 6 group1136_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 59 [1056], .cut 59 [1056], .cut 120 [1026, 1088], .cut 214 [69, 1088], .cut 26 [2053, 1088], .cut 27 [69, 1088], .cut 26 [2053, 1088], .cut 1 [3074, 2054, 1120], .cut 234 [2053, 1088], .cut 36 [1088, 6, 1120], .cut 59 [1056], .cut 59 [1056]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1136 : excluded 0xffffffffcccccccc target 7 nodeState1136 :=
  joinSelected (ps := ([nodeState1137] ++ ([nodeState1142] ++ (group1136_0States ++ ([nodeState1144] ++ (group1136_1States ++ ([nodeState1145] ++ (group1136_2States ++ ([nodeState1146] ++ ([nodeState1147] ++ (group1136_3States ++ ([nodeState1148] ++ (group1136_4States ++ ([nodeState1149] ++ (group1136_5States ++ ([nodeState1150] ++ (group1136_6States ++ ([nodeState1151] ++ (group1136_7States ++ ([nodeState1152] ++ (group1136_8States ++ ([nodeState1153] ++ (group1136_9States ++ []))))))))))))))))))))))) (codes := (readCodes 240 0x86469c69c000823bb082300082369c1c7000864bb01c70004d869c498000bab926498000bab69c69c0004d89264d8000bab8230870004d89270870004d88234d8000bab9279230004dc92649c00079769c7970007979267970004dc69c4dc0007978237970004dca2b4dc0004dc8234dc000797a2b7970007974d87970004dcbab4dc0004dc4d84d8000797bab7970001d89261d800078f69c78f00078f92678f0001d869c1d800078f82378f0001d8c331d80001d88231d800078fc3378f00078f86678f0002dc4d80d80002dc8662dc00078f4d878f00078fba77870001d87977870001d8ba71d800078f79778f0001e669c69c000b8f926b8f000b8f69cb8f0001e6926d18000b8f000b8f0001e68230a30001e6000907000b8f823907000b8f4d8b8f0000008660e60000004d84d8000b8f866b8f000b8f797b870001e6ba7b870001e6797797000b8fba7b8f00000078f78f000b8fa7ab8f000b8f78f78f000000a7aa5c)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1137] from ⟨nodeBound1137, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1142] from ⟨nodeBound1142, True.intro⟩) (verified_append group1136_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1144] from ⟨nodeBound1144, True.intro⟩) (verified_append group1136_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1145] from ⟨nodeBound1145, True.intro⟩) (verified_append group1136_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1146] from ⟨nodeBound1146, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1147] from ⟨nodeBound1147, True.intro⟩) (verified_append group1136_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1148] from ⟨nodeBound1148, True.intro⟩) (verified_append group1136_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1149] from ⟨nodeBound1149, True.intro⟩) (verified_append group1136_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1150] from ⟨nodeBound1150, True.intro⟩) (verified_append group1136_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1151] from ⟨nodeBound1151, True.intro⟩) (verified_append group1136_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1152] from ⟨nodeBound1152, True.intro⟩) (verified_append group1136_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1153] from ⟨nodeBound1153, True.intro⟩) (verified_append group1136_9 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))))))))))))))))

def nodeState1154 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group1154_0States : List Position := (readCodes 7 0xb60a60960860b50750350).map (stepNumber 0xffffffffcccccccc nodeState1154)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1154_0 : verifiedNodes 0xffffffffcccccccc target 6 group1154_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [3074, 2054], .cut 1 [3074, 2054, 1120], .cut 26 [2053, 1088], .cut 36 [1088, 6, 1120], .cut 26 [2053, 1088], .cut 26 [2053, 1088]] (by decide +kernel)

def nodeState1155 : Position := ([0xcccc, 0x8c8c8c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def group1155_0States : List Position := (readCodes 2 0x130110).map (stepNumber 0xffffffffcccccccc nodeState1155)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1155_0 : verifiedNodes 0xffffffffcccccccc target 5 group1155_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112, 2054, 1120], .cut 4 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1156 : Position := ([0x8c8c8c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1156 : excluded 0xffffffffcccccccc target 5 nodeState1156 :=
  joinSelected (ps := []) (codes := (readCodes 57 0x69c807807847498b8fb8f4d8807c1780790749c7977974dc80780f807a07b87b874d8b8f29c29c9262dc807917807c0778f78fb8f4d80dc797b9779769c926d18d180874d8b8f4d8b8f4dc7974dc7972dc2fa2dca5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group1155_1States : List Position := (readCodes 1 0x360).map (stepNumber 0xffffffffcccccccc nodeState1155)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1155_1 : verifiedNodes 0xffffffffcccccccc target 5 group1155_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1155 : excluded 0xffffffffcccccccc target 6 nodeState1155 :=
  joinSelected (ps := (group1155_0States ++ ([nodeState1156] ++ (group1155_1States ++ [])))) (codes := (readCodes 61 0x69cd17d1786349849869c4d8c17c174d8d1749c7977974dc7974dcd177977974dc4d879792669c92669c917917823d178664d88664d87a7797b97797000b8fb8f69cb8fd17907907b8f4d8000b8fb87b87000b8f78fb8f1e6000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1155_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1156] from ⟨nodeBound1156, True.intro⟩) (verified_append group1155_1 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
