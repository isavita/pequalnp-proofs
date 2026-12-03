import RowSlice0438

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1117_3States : List Position := (readCodes 1 0x651).map (stepNumber 0xffffffffcccccccc nodeState1117)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1117_3 : verifiedNodes 0xffffffffcccccccc target 8 group1117_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2052]] (by decide +kernel)

def nodeState1189 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 193166154173580, 281470681795788, 5787213826776645696, 2)

def group1189_0States : List Position := (readCodes 2 0x510410).map (stepNumber 0xffffffffcccccccc nodeState1189)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1189_0 : verifiedNodes 0xffffffffcccccccc target 7 group1189_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 130 [3074], .cut 2 [3074]] (by decide +kernel)

def nodeState1190 : Position := ([0xcccc4040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 3435937856, 3435973836, 193166154173580, 2)

def nodeState1191 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccc4040, 0x5050505040404040, 0x5555555544444444], 3689348817318854720, 3435937856, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1191 : excluded 0xffffffffcccccccc target 6 nodeState1191 :=
  joinSelected (ps := []) (codes := (readCodes 77 0x7a069c82369c86382392792782349869c4d84978234d84d892749c7977974dc4dc7977974dc823797797a237974dc4d8797a3a78f78f69ca7a78f78fa7a82378f78f1d878f4d886678f787787ba778f69c907907e1c0a39079070a3b8f9079070a39070a34d8907b0790790790fd07907907917)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1190_0States : List Position := (readCodes 6 0x261161360260160060).map (stepNumber 0xffffffffcccccccc nodeState1190)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1190_0 : verifiedNodes 0xffffffffcccccccc target 6 group1190_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5], .cut 7 [3074, 1029], .cut 34 [2181], .cut 36 [1093], .cut 59 [128, 2054], .cut 130 [69]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1190 : excluded 0xffffffffcccccccc target 7 nodeState1190 :=
  joinSelected (ps := ([nodeState1191] ++ (group1190_0States ++ []))) (codes := (readCodes 96 0x7a082469c82369c82392792782349869c4d84974d88668234d849c7977974dc4dc7977974dc79782b8237977974dc4d8797a3a78f78f69ca7a78f78fa7a78f83382378f78f4d886678f787787ba778f69c0a369c0e30a30000000a31e64d80a34d81e47970a37972a378f0a378fa7a69ce3a69ce3a0000000000000004d88664d8866797ba7797ba778fa7a78f1d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1191] from ⟨nodeBound1191, True.intro⟩) (verified_append group1190_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group1189_1States : List Position := (readCodes 25 0x571171871961561161b51a51951851b41a41941841b31731331a31931531131831b21721710).map (stepNumber 0xffffffffcccccccc nodeState1189)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1189_1 : verifiedNodes 0xffffffffcccccccc target 7 group1189_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074], .cut 33 [3074], .cut 6 [4, 3107], .cut 3 [3074], .cut 4 [3074], .cut 236 [3074], .cut 4 [3074], .cut 3 [3074, 2053], .cut 3 [3074], .cut 3 [3074, 2053], .cut 3 [3074], .cut 1 [68, 3107], .cut 27 [], .cut 6 [2052, 3107], .cut 1 [3140, 3107], .cut 19 [3074], .cut 16 [3073, 2052], .cut 19 [3074, 2053], .cut 19 [3074], .cut 26 [1028], .cut 226 [1026], .cut 26 [1028], .cut 6 [3074], .cut 1 [3074, 1061], .cut 226 [1026]] (by decide +kernel)

def group1189_2States : List Position := (readCodes 14 0x463b72772372572872b62762362b71771371a71971).map (stepNumber 0xffffffffcccccccc nodeState1189)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1189_2 : verifiedNodes 0xffffffffcccccccc target 7 group1189_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074, 1061], .cut 1 [2052, 3107], .cut 6 [3074], .cut 6 [2052, 3107], .cut 6 [3074], .cut 34 [2112, 2053], .cut 34 [2112, 2053], .cut 34 [2112, 2053], .cut 33 [3074], .cut 226 [1026], .cut 34 [2112, 2053], .cut 34 [2112, 2053], .cut 34 [2112, 2053], .cut 8 [3074, 2053]] (by decide +kernel)

def nodeState1192 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x50ff50ff40cc40cc, 0x5555555544444444], 5836472699329462476, 71777214291247308, 5787213826776645696, 1)

def group1192_0States : List Position := (readCodes 6 0x362062361261161061).map (stepNumber 0xffffffffcccccccc nodeState1192)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1192_0 : verifiedNodes 0xffffffffcccccccc target 6 group1192_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 34 [1124], .cut 3 [3074, 2053], .cut 3 [3074, 1028], .cut 4 [3074, 2053], .cut 108 [2112, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1192 : excluded 0xffffffffcccccccc target 7 nodeState1192 :=
  joinSelected (ps := (group1192_0States ++ [])) (codes := (readCodes 41 0x7a069cd3669c82469c82369ca2b823823a2b4984974974d7a6e497497a6e497866823497d367977977984dc00078f78f0000000000000002abb8fb8f2ab)) (by decide) (by decide) (by decide +kernel) (verified_append group1192_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1189_3States : List Position := (readCodes 1 0x663).map (stepNumber 0xffffffffcccccccc nodeState1189)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1189_3 : verifiedNodes 0xffffffffcccccccc target 7 group1189_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 184 [3074, 2053]] (by decide +kernel)

def nodeState1193 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1193_0States : List Position := (readCodes 3 0x362062161).map (stepNumber 0xffffffffcccccccc nodeState1193)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1193_0 : verifiedNodes 0xffffffffcccccccc target 6 group1193_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 224 [], .cut 4 [3074, 2053], .cut 34 [2112, 2053]] (by decide +kernel)

def nodeState1194 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1194 : excluded 0xffffffffcccccccc target 6 nodeState1194 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x69c7a082369c4978668234974dc82b79779782378f78fd278239278239270a3b0f907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1193_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState1193)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1193_1 : verifiedNodes 0xffffffffcccccccc target 6 group1193_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1193 : excluded 0xffffffffcccccccc target 7 nodeState1193 :=
  joinSelected (ps := (group1193_0States ++ ([nodeState1194] ++ (group1193_1States ++ [])))) (codes := (readCodes 32 0x7a082469c82369c8230000008234984974974d7fbb49786682349749c49cd364dc79700078f78f0000000a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1193_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1194] from ⟨nodeBound1194, True.intro⟩) (verified_append group1193_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState1195 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group1195_0States : List Position := (readCodes 3 0x372371171).map (stepNumber 0xffffffffcccccccc nodeState1195)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1195_0 : verifiedNodes 0xffffffffcccccccc target 6 group1195_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [3074, 1061], .cut 108 [2112], .cut 108 [2112, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1195 : excluded 0xffffffffcccccccc target 7 nodeState1195 :=
  joinSelected (ps := (group1195_0States ++ [])) (codes := (readCodes 31 0x7a0a2c69c82369c82392792782369c498498a6e49749882682349849c00078f78f69c00069c00069c69cb8fb8f2eb)) (by decide) (by decide) (by decide +kernel) (verified_append group1195_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState1196 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group1196_0States : List Position := (readCodes 4 0x176372371171).map (stepNumber 0xffffffffcccccccc nodeState1196)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1196_0 : verifiedNodes 0xffffffffcccccccc target 6 group1196_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [3074, 1061], .cut 6 [3074, 3108], .cut 34 [2112, 2053], .cut 41 [3074, 2053]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
