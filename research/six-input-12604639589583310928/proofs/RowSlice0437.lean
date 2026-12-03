import RowSlice0436

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState1176 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group1176_0States : List Position := (readCodes 4 0x361061160350).map (stepNumber 0xffffffffcccccccc nodeState1176)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1176_0 : verifiedNodes 0xffffffffcccccccc target 6 group1176_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074], .cut 120 [1026, 1088], .cut 62 [1061], .cut 18 [3232, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1176 : excluded 0xffffffffcccccccc target 7 nodeState1176 :=
  joinSelected (ps := (group1176_0States ++ [])) (codes := (readCodes 81 0x92669c82369c86382392792782349869c4d8bab8234d84d892749c7977974dc4dc7977974dc7974dc4dc7977974dc4d87971d878f78f1d81d878f78f1d878f1d81d878f78f0d82dc78f7877871d878f69cb8fb8fe3a000b8f000b8f823907b8f8664d8b8fb87b87797b8f78fb8f78fa7a69ce3a69ce3a000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1176_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1164_2States : List Position := (readCodes 17 0x762662562462b71871b61761361b70a70970870960560160950).map (stepNumber 0xffffffffcccccccc nodeState1164)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1164_2 : verifiedNodes 0xffffffffcccccccc target 7 group1164_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3073, 2053], .cut 36 [3141], .cut 120 [1026], .cut 26 [1029], .cut 26 [], .cut 1 [3074, 1062], .cut 1 [2053, 3107], .cut 26 [], .cut 18 [3232], .cut 18 [3232], .cut 18 [3232], .cut 62 [3074], .cut 18 [3232], .cut 33 [3074, 2054], .cut 73 [], .cut 62 [], .cut 34 [2112, 2054]] (by decide +kernel)

def nodeState1177 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1177 : excluded 0xffffffffcccccccc target 7 nodeState1177 :=
  joinSelected (ps := []) (codes := (readCodes 43 0xd36c3469c82369c82392792682349849869c4d8bab4d88268234d849c7977974dc4dc7977974dc79782b8237977974dc4d87971d869cb8fb8fe3a69ce3a69ce3a)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)

def group1164_3States : List Position := (readCodes 2 0x463772).map (stepNumber 0xffffffffcccccccc nodeState1164)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1164_3 : verifiedNodes 0xffffffffcccccccc target 7 group1164_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112, 2054], .cut 8 [3074, 2054]] (by decide +kernel)

def nodeState1178 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x50ff50ff40cc40cc, 0x5555555544444444], 5836472699329462476, 71777214291247308, 5787213826776645696, 1)

def group1178_0States : List Position := (readCodes 6 0x361061360260160060).map (stepNumber 0xffffffffcccccccc nodeState1178)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1178_0 : verifiedNodes 0xffffffffcccccccc target 6 group1178_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 9 [], .cut 8 [3074, 2054], .cut 8 [3074, 1028], .cut 62 [101], .cut 9 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1178 : excluded 0xffffffffcccccccc target 7 nodeState1178 :=
  joinSelected (ps := (group1178_0States ++ [])) (codes := (readCodes 41 0x92669c92669c82469c82369ca2b823823a2b49849869c4d8a6e4d84d8bab4d88668234d892679779769c4dc2dc78f78f2dc000b8fb8f000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1178_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1164_4States : List Position := (readCodes 1 0x663).map (stepNumber 0xffffffffcccccccc nodeState1164)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1164_4 : verifiedNodes 0xffffffffcccccccc target 7 group1164_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 184 [3074, 2054]] (by decide +kernel)

def nodeState1179 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1179_0States : List Position := (readCodes 3 0x361061160).map (stepNumber 0xffffffffcccccccc nodeState1179)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1179_0 : verifiedNodes 0xffffffffcccccccc target 6 group1179_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 235 [3141], .cut 69 [3074, 2054], .cut 9 [3074, 2054]] (by decide +kernel)

def nodeState1180 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

def group1180_0States : List Position := (readCodes 2 0x361160).map (stepNumber 0xffffffffcccccccc nodeState1180)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1180_0 : verifiedNodes 0xffffffffcccccccc target 5 group1180_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 135 [1061], .cut 9 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1180 : excluded 0xffffffffcccccccc target 6 nodeState1180 :=
  joinSelected (ps := (group1180_0States ++ [])) (codes := (readCodes 21 0x69c82482369c4d88668234d84dc82b7977971d878f78f1d8000b0f907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group1180_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1179_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState1179)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1179_1 : verifiedNodes 0xffffffffcccccccc target 6 group1179_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1179 : excluded 0xffffffffcccccccc target 7 nodeState1179 :=
  joinSelected (ps := (group1179_0States ++ ([nodeState1180] ++ (group1179_1States ++ [])))) (codes := (readCodes 32 0xb2e82469c82369c82300000082349849869c4d8bab4d88668234d849c49c9264dc7971d878f78f1d8000b8fb8f000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1179_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1180] from ⟨nodeBound1180, True.intro⟩) (verified_append group1179_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState1181 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1181 : excluded 0xffffffffcccccccc target 7 nodeState1181 :=
  joinSelected (ps := []) (codes := (readCodes 31 0xb2ea2c69c82369c82392792682369c498498a6ebab49882682349849c29c78f78f2dc69cb8fb8fe3a69ce3a69ce3a)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)

def nodeState1182 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group1182_0States : List Position := (readCodes 1 0x176).map (stepNumber 0xffffffffcccccccc nodeState1182)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1182_0 : verifiedNodes 0xffffffffcccccccc target 6 group1182_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1182 : excluded 0xffffffffcccccccc target 7 nodeState1182 :=
  joinSelected (ps := (group1182_0States ++ [])) (codes := (readCodes 34 0x92669c00069c82369ca2b69c8239279268234986a069c498bab4988268234987971d878f78f1d869cb8fb8fe3a69ce3a69ce3a)) (by decide) (by decide) (by decide +kernel) (verified_append group1182_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1164_5States : List Position := (readCodes 12 0xb76776765665565465a74674974474964564).map (stepNumber 0xffffffffcccccccc nodeState1164)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1164_5 : verifiedNodes 0xffffffffcccccccc target 7 group1164_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [69], .cut 27 [69], .cut 26 [2053], .cut 27 [69], .cut 26 [2053], .cut 26 [2053], .cut 64 [3074, 2054], .cut 16 [3073, 2053], .cut 64 [3074, 2054], .cut 64 [3074, 2054], .cut 26 [2053], .cut 26 [2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1164 : excluded 0xffffffffcccccccc target 8 nodeState1164 :=
  joinSelected (ps := (group1164_0States ++ ([nodeState1165] ++ (group1164_1States ++ ([nodeState1166] ++ ([nodeState1176] ++ (group1164_2States ++ ([nodeState1177] ++ (group1164_3States ++ ([nodeState1178] ++ (group1164_4States ++ ([nodeState1179] ++ ([nodeState1181] ++ ([nodeState1182] ++ (group1164_5States ++ []))))))))))))))) (codes := (readCodes 231 0x926864e3a82482369c69c823e3a82386469c69c82300082392700092792700092782300082300000049800069c69c4d80004d8000000bab4d88234d88669278668668238234d89274d84dc00049c79769c7977970007974dc69c4dc4dc0004dc7970007977970007974dc0004dc797823797c7aa2b82bc7a823823797a2b7977974d87974dca6e4dc4dc4d84d8797a6e7971d80001d878f69c78f78f00078f1d869c1d81d80001d878f00078f78f00078f1d80001d878f82378fa7ac33833a7a82382378fc3378f78f86678f2dc4d80d82dc8662dc78f4d878f78fba77871d87977871d8ba71d878f79778f00069c69cb8fe3ab8fb8f69cb8f000e3ae3a00000000000069c69c000e3ae3a00069c69c000e3ae3a0000000000000000000004d84d80008668660004d84d80008668660004dc4dc0007977970004dc4dc0007977970001d81d800078f78f0001d81d800078f78f0000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1164_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1165] from ⟨nodeBound1165, True.intro⟩) (verified_append group1164_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1166] from ⟨nodeBound1166, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1176] from ⟨nodeBound1176, True.intro⟩) (verified_append group1164_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1177] from ⟨nodeBound1177, True.intro⟩) (verified_append group1164_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1178] from ⟨nodeBound1178, True.intro⟩) (verified_append group1164_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1179] from ⟨nodeBound1179, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1181] from ⟨nodeBound1181, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1182] from ⟨nodeBound1182, True.intro⟩) (verified_append group1164_5 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
