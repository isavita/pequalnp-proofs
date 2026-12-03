import RowSlice0434

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1131_6 : verifiedNodes 0xffffffffcccccccc target 7 group1131_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074, 2054], .cut 1 [3074, 2054], .cut 40 [3074, 2054], .cut 1 [3074, 2054], .cut 41 [3074, 2054]] (by decide +kernel)

def nodeState1162 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group1162_0States : List Position := (readCodes 6 0x371071370270170070).map (stepNumber 0xffffffffcccccccc nodeState1162)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1162_0 : verifiedNodes 0xffffffffcccccccc target 6 group1162_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 129 [69], .cut 56 [1029], .cut 8 [2053], .cut 36 [1088, 6], .cut 35 [69], .cut 36 [1088, 6]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1162 : excluded 0xffffffffcccccccc target 7 nodeState1162 :=
  joinSelected (ps := (group1162_0States ++ [])) (codes := (readCodes 36 0x69ca6c823823a6c824823823863a6e4d84d8a6e498498bab4d84d88668234d84dc9267972dc78f78f2dc000b8fb8f000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1162_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1131_7States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState1131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1131_7 : verifiedNodes 0xffffffffcccccccc target 7 group1131_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [3074, 2054]] (by decide +kernel)

def nodeState1163 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group1163_0States : List Position := (readCodes 6 0x361061360260160060).map (stepNumber 0xffffffffcccccccc nodeState1163)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1163_0 : verifiedNodes 0xffffffffcccccccc target 6 group1163_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 41 [1029], .cut 8 [2053], .cut 26 [3075], .cut 112 [69], .cut 9 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1163 : excluded 0xffffffffcccccccc target 7 nodeState1163 :=
  joinSelected (ps := (group1163_0States ++ [])) (codes := (readCodes 34 0x69c824823823863823a2ba2b823498498bab4d84d8babbab4d84d88668234d87971d878f78f1d8000b8fb8f000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1163_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1131_8States : List Position := (readCodes 12 0xf65e65d65c65f64e64d64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState1131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1131_8 : verifiedNodes 0xffffffffcccccccc target 7 group1131_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [3074, 2054], .cut 24 [3074, 2054], .cut 25 [3074, 2054], .cut 24 [3074, 2054], .cut 26 [2053], .cut 27 [69], .cut 26 [2053], .cut 1 [3074, 2054], .cut 64 [3074, 2054], .cut 66 [3074, 2054], .cut 64 [3074, 2054], .cut 64 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1131 : excluded 0xffffffffcccccccc target 8 nodeState1131 :=
  joinSelected (ps := (group1131_0States ++ ([nodeState1132] ++ (group1131_1States ++ ([nodeState1134] ++ (group1131_2States ++ ([nodeState1136] ++ ([nodeState1154] ++ (group1131_3States ++ ([nodeState1157] ++ (group1131_4States ++ ([nodeState1159] ++ (group1131_5States ++ ([nodeState1161] ++ (group1131_6States ++ ([nodeState1162] ++ (group1131_7States ++ ([nodeState1163] ++ (group1131_8States ++ []))))))))))))))))))) (codes := (readCodes 248 0x86492682400082369c69c00082392682300086469c69c0004d869c498000bab926498000bab69c69c0004d89264d80004d88234d80008669278660008668238230004d89274d80004dc92649c00079769c7970007979267970004dc69c4dc000797823797000c7aa2b82b000c7a823823000797a2b7970007974d87970004dcbab4dc0004dc4d84d8000797bab7970001d89261d800078f69c78f00078f92678f0001d869c1d800078f82378f000a7ac33833000a7a82382300078fc3378f00078f86678f0002dc4d80d80002dc8662dc00078f4d878f00078fba77870001d87977870001d8ba71d800078f79778f00000069c69c000b8f926b8f000b8f69cb8f00000092692600000069c69c00000092692600000069c1c70000009261c70000000000000000004d80870000008660870000004d84d80000008668660000004dc4dc0000007977970000004dc4dc0000007977970000001d81d800000078f78f0000001d81d800000078f78f0000000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1131_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1132] from ⟨nodeBound1132, True.intro⟩) (verified_append group1131_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1134] from ⟨nodeBound1134, True.intro⟩) (verified_append group1131_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1136] from ⟨nodeBound1136, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1154] from ⟨nodeBound1154, True.intro⟩) (verified_append group1131_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1157] from ⟨nodeBound1157, True.intro⟩) (verified_append group1131_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1159] from ⟨nodeBound1159, True.intro⟩) (verified_append group1131_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1161] from ⟨nodeBound1161, True.intro⟩) (verified_append group1131_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1162] from ⟨nodeBound1162, True.intro⟩) (verified_append group1131_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1163] from ⟨nodeBound1163, True.intro⟩) (verified_append group1131_8 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))))))

def nodeState1164 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group1164_0States : List Position := (readCodes 7 0x830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState1164)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1164_0 : verifiedNodes 0xffffffffcccccccc target 7 group1164_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [3074], .cut 26 [5], .cut 130 [3074], .cut 0 [3074], .cut 0 [3074], .cut 63 [3074], .cut 8 [3074]] (by decide +kernel)

def nodeState1165 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff8ccc8ccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 71777216640093388, 2358021260, 71777214291247308, 1)

def group1165_0States : List Position := (readCodes 7 0x363263163063172262162).map (stepNumber 0xffffffffcccccccc nodeState1165)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1165_0 : verifiedNodes 0xffffffffcccccccc target 6 group1165_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [], .cut 11 [3074, 2054], .cut 77 [1026], .cut 8 [], .cut 9 [], .cut 11 [3074, 2054], .cut 8 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1165 : excluded 0xffffffffcccccccc target 7 nodeState1165 :=
  joinSelected (ps := (group1165_0States ++ [])) (codes := (readCodes 99 0x1c782469c82369c82392792782349869c4d80874d88668234d869ce3a69ce3a000000000000823a2b823a2b4d8a6e4d8a6e49c49c0004dc4dc0000004dc4dca2b8234dc4d84dc4d8a6e7971d878f78f1d81d878f78f1d878f83382378f78f0d82dc78f78f1d81d878f78f1d81d878f69cb8fb8f0e30a3b8fb8f0a3907b8f0a34d8b8fb8f0a30a3b8fb8f0a34dcb8f78fb8f78f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1165_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1164_1States : List Position := (readCodes 6 0xb40a40940840b30a30).map (stepNumber 0xffffffffcccccccc nodeState1164)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1164_1 : verifiedNodes 0xffffffffcccccccc target 7 group1164_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [3074], .cut 8 [3074], .cut 1 [69, 3107], .cut 36 [1088], .cut 27 [], .cut 1 [3141, 3107]] (by decide +kernel)

def nodeState1166 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def nodeState1167 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def nodeState1168 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

def group1168_0States : List Position := (readCodes 3 0x150240140).map (stepNumber 0xffffffffcccccccc nodeState1168)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1168_0 : verifiedNodes 0xffffffffcccccccc target 4 group1168_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [3141, 35, 2055, 1152], .cut 62 [133, 1120, 1127], .cut 30 [3141, 2086, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1168 : excluded 0xffffffffcccccccc target 5 nodeState1168 :=
  joinSelected (ps := (group1168_0States ++ [])) (codes := (readCodes 57 0xd1869cd17d170e30a3d17087087498b8fb8f4d84d8b8fb8f4d8b8fd1790790749c7977974dc4dc7977974dc7974dcd17797b87b874d8b8f29c29c0002dc2dc0000002dc9179172dcd1778f78fb8f4d80dc797b97797)) (by decide) (by decide) (by decide +kernel) (verified_append group1168_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
